/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.CutFibers
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.InverseBranches
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Ordered branches and regular gaps

The order of the projected points determines a cut uniquely and persists between successive events.

The private lemmas are taken from the generic slicing proof at commit
`1b209bc`, restricted to the dependencies of the component-marked slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs
open Set Filter CategoryTheory
open scoped Topology

private theorem eventually_lt_of_derivatives {f g : ℝ → ℝ} {df dg z : ℝ}
    (hf : HasDerivAt f df z) (hg : HasDerivAt g dg z) (he : f z = g z) (side : Base)
    (hs : side.select (dg < df) (df < dg)) :
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, f w < g w := by
  let h w := g w - f w
  have d : HasDerivAt h (dg-df) z := hg.sub hf
  have zero : h z = 0 := sub_eq_zero.mpr he.symm
  cases side with
  | bottom =>
    have slope := (hasDerivAt_iff_tendsto_slope_left_right.mp d).1.eventually
      (gt_mem_nhds (sub_neg.mpr (show dg < df from hs)))
    filter_upwards [slope,self_mem_nhdsWithin] with w hw hlt
    rw [slope_comm] at hw
    exact sub_pos.mp (zero ▸ (slope_neg_iff_of_le (show w ≤ z from le_of_lt hlt)).mp hw)
  | top =>
    have slope := (hasDerivAt_iff_tendsto_slope_left_right.mp d).2.eventually
      (lt_mem_nhds (sub_pos.mpr (show df < dg from hs)))
    filter_upwards [slope,self_mem_nhdsWithin] with w hw hlt
    exact sub_pos.mp (zero ▸ (slope_pos_iff_of_le (show z ≤ w from le_of_lt hlt)).mp hw)

namespace StandardProjection
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Core points with nonzero height velocity, which carry a signed cut color. -/
private abbrev RegularPoint (G : ColoredRibbonSurface C s t) := {p : G.surface.CorePoint // (G.surface.tangent p).2 ≠ 0}

/-- The abscissa order near a level with regular branches, with first derivatives
distinguishing branches that meet at the level. -/
private def precedes_on_side (G : ColoredRibbonSurface C s t) (side : Base) (p q : G.surface.CorePoint) : Prop :=
  (G.surface.location p).1 < (G.surface.location q).1 ∨
    (G.surface.location p).1 = (G.surface.location q).1 ∧
    side.select (G.surface.heightSlope q < G.surface.heightSlope p)
      (G.surface.heightSlope p < G.surface.heightSlope q)

/-- The signed colors of a complete ordered list of regular interior branches are
the colors of every sufficiently close regular cut on the indicated side. -/
private theorem eventually_exists_cutContext_of_ordered_branches (side : Base) {z : ℝ}
    (pts : List (RegularPoint G))
    (level : ∀ b ∈ pts, (G.surface.location b.val).2 = z ∧ G.surface.InteriorParameter b.val)
    (cover : ∀ q : G.surface.CorePoint, (G.surface.location q).2 = z → ∃ b ∈ pts, b.val = q)
    (ord : pts.Pairwise fun p q ↦ precedes_on_side G side p.val q.val) :
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ L : CutContext G w univ,
      L.colors = pts.map fun b ↦ regularColor G b.val b.property := by
  let P := G.surface
  let point (i : Fin pts.length) := pts[i].val
  have branch (i : Fin pts.length) := P.exists_regular_height_branch (point i)
    (level _ (List.getElem_mem i.isLt)).2 pts[i].property
  dsimp only at branch
  have atLevel (i : Fin pts.length) : (P.location (point i)).2 = z :=
    (level _ (List.getElem_mem i.isLt)).1
  simp only [atLevel] at branch
  choose f fz _ dx left near using branch
  let x (i : Fin pts.length) w := (P.projectedCore (point i).1 (f i w)).1
  have xz (i : Fin pts.length) : x i z = (P.location (point i)).1 :=
    congrArg (fun u ↦ (P.projectedCore (point i).1 u).1) (fz i)
  have order (i j : Fin pts.length) :
      ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, i < j → x i w < x j w := by
    by_cases h : i < j
    · obtain hl | ⟨he,hs⟩ := List.pairwise_iff_getElem.mp ord i.val j.val i.isLt j.isLt h
      · have init : x i z < x j z := by rw [xz,xz]; exact hl
        exact (((dx i).continuousAt.eventually_lt (dx j).continuousAt init).filter_mono
          nhdsWithin_le_nhds).mono fun _ hw _ ↦ hw
      · have init : x i z = x j z := by rw [xz,xz]; exact he
        exact (eventually_lt_of_derivatives (dx i) (dx j) init side hs).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ hij ↦ (h hij).elim
  have allBranches := P.eventually_height_branches_exhaust point (z := z) (by
    intro q hq
    obtain ⟨b,hb,he⟩ := cover q hq
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨j,hj⟩,congrArg Subtype.val eq |>.trans he⟩) f left
  filter_upwards [(allBranches.and (eventually_all.mpr near)).filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr fun i ↦ eventually_all.mpr (order i)] with w ⟨exhaust,hw⟩ ho
  let g i := P.corePointAt (point i).1 (f i w) (hw i).2.1
  have loc i : P.location (g i) = P.projectedCore (point i).1 (f i w) := P.location_corePointAt ..
  have vel i : P.tangent (g i) = deriv (P.projectedCore (point i).1) (f i w) := P.tangent_corePointAt ..
  have reg i : (P.tangent (g i)).2 ≠ 0 := vel i ▸ (hw i).2.2.1
  let L : CutContext G w univ := {
    points := List.ofFn g
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨(congrArg Prod.snd (loc i)).trans (hw i).1,mem_univ _⟩
      · rintro ⟨hq,_⟩
        obtain ⟨i,he⟩ := exhaust q hq
        exact ⟨i,P.injective_corePoint ((P.coreCurve_corePointAt ..).trans he.symm)⟩
    ordered := List.pairwise_ofFn.mpr (by
      intro i j hij
      change (P.location (g i)).1 < (P.location (g j)).1
      rw [loc,loc]
      exact ho i j hij)
    regular := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact reg i }
  refine ⟨L,List.ext_getElem (by simp [L,CutContext.colors]) ?_⟩
  intro j hj hj'
  simp only [L,CutContext.colors,List.getElem_map,List.getElem_attach,List.getElem_ofFn]
  let i : Fin pts.length := ⟨j,by simpa using hj'⟩
  change regularColor G (g i) _ = regularColor G (point i) _
  unfold regularColor
  rw [vel i,show (g i).1 = (point i).1 from rfl]
  exact if_congr (hw i).2.2.2 rfl rfl

/-- The regular points of a cut, in the order in which the cut reads them. -/
private def CutContext.regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R) : List (RegularPoint G) :=
  L.points.attach.map fun p ↦ ⟨p.val,L.regular p.val p.property⟩

private theorem CutContext.mem_regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R)
    (p : RegularPoint G) : p ∈ L.regularPoints ↔ p.val ∈ L.points := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact q.property
  · intro hp
    exact List.mem_map.mpr ⟨⟨p,hp⟩,List.mem_attach ..,Subtype.ext rfl⟩

private theorem CutContext.ordered_regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R)
    (side : Base) : L.regularPoints.Pairwise fun p q ↦ precedes_on_side G side p.val q.val := by
  have h := (List.pairwise_map (f := Subtype.val)).mp (show (L.points.attach.map Subtype.val).Pairwise _
    by rw [List.attach_map_subtype_val]; exact L.ordered)
  exact List.pairwise_map.mpr (h.imp fun hp ↦ Or.inl hp)

private theorem CutContext.colors_regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R) :
    L.regularPoints.map (fun p ↦ regularColor G p.val p.property) = L.colors := by
  simp only [CutContext.regularPoints,CutContext.colors,List.map_map,Function.comp_def]

end StandardProjection
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs
open Set Filter CategoryTheory
open scoped Topology
namespace RibbonSurface
variable {k l : ℕ} (P : RibbonSurface k l)

/-- Fiberwise neighborhood induction, in real lifts at the annular seam. -/
private theorem eventually_forall_corePoint_of_germ {z : ℝ} (Q : P.CorePoint → Prop)
    (germ : ∀ p : P.CorePoint, (P.location p).2 = z →
      ∀ᶠ u in 𝓝 p.2.val, ∀ h : P.AdmissibleParameter p.1 u, Q (P.corePointAt p.1 u h)) :
    ∀ᶠ w in 𝓝 z, ∀ p : P.CorePoint, (P.location p).2 = w → Q p := by
  let J := Icc (0 : ℝ) 1
  have near (r : P.Strand) : ∀ᶠ w in 𝓝 z, ∀ v : J, P.heightFunction r v = w →
      Q (P.corePointAt r v (P.admissibleParameter_of_mem_Icc r v.property)) := by
    have closed : IsClosedMap (fun v : J ↦ P.heightFunction r v) :=
      ((P.contDiff_projectedCore r).snd.continuous.comp continuous_subtype_val).isClosedMap
    apply closed.eventually_nhds_fiber
    intro v hv
    let adm := P.admissibleParameter_of_mem_Icc r v.property
    let p := P.corePointAt r v adm
    have hz := (congrArg Prod.snd (P.location_corePointAt r v adm)).trans hv
    obtain ⟨j,hj,_,shift⟩ := P.exists_coreParam_shift r v adm
    have tends : Tendsto (fun a : J ↦ a.val + j) (𝓝 v) (𝓝 p.2.val) :=
      hj ▸ (continuous_subtype_val.add continuous_const).continuousAt
    filter_upwards [tends.eventually (germ p hz)] with a ha
    obtain ⟨h,eq⟩ := shift a (P.admissibleParameter_of_mem_Icc r a.property)
    exact eq ▸ ha h
  filter_upwards [eventually_all.mpr near] with w hw p hp
  rw [← P.corePointAt_self p]
  exact hw p.1 ⟨p.2.val,P.coreParam_mem_Icc p⟩ hp

end RibbonSurface
namespace StandardProjection.CutContext
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Transport a regular sublist of a level into a possibly different horizontal
range. The range must include exactly the same germs on the central fiber. -/
private theorem eventually_exists_in_range {z : ℝ} {A B : Set ℝ} (L : CutContext G z A)
    (inter : ∀ p ∈ L.points, G.surface.InteriorParameter p)
    (stable : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      ∀ᶠ u in 𝓝 p.2.val, (G.surface.projectedCore p.1 u).1 ∈ B ↔ p ∈ L.points) :
    ∀ᶠ w in 𝓝 z, ∃ M : CutContext G w B, M.colors = L.colors := by
  let P := G.surface
  let p (i : Fin L.points.length) := L.points[i]
  have mem i : p i ∈ L.points := List.getElem_mem i.isLt
  have lev i : (P.location (p i)).2 = z := ((L.complete _).mp (mem i)).1
  have branches i := P.exists_regular_height_branch (p i) (inter _ (mem i)) (L.regular _ (mem i))
  dsimp only at branches
  simp only [lev] at branches
  choose f fz cont _ left near using branches
  let pic i w := P.projectedCore (p i).1 (f i w)
  have atZ i : pic i z = P.location (p i) := congrArg (P.projectedCore (p i).1) (fz i)
  have inside i : ∀ᶠ w in 𝓝 z, (pic i w).1 ∈ B := by
    have toParam : Tendsto (f i) (𝓝 z) (𝓝 (p i).2.val) := fz i ▸ cont i
    exact (toParam.eventually (stable _ (lev i))).mono fun _ h ↦ h.mpr (mem i)
  have ordered (i j : Fin L.points.length) :
      ∀ᶠ w in 𝓝 z, i < j → (pic i w).1 < (pic j w).1 := by
    by_cases hij : i < j
    · have cx i : ContinuousAt (fun w ↦ (pic i w).1) z :=
        (P.contDiff_projectedCore _).fst.continuous.continuousAt.comp (cont i)
      apply ((cx i).eventually_lt (cx j) ?_).mono (fun _ h _ ↦ h)
      rw [atZ,atZ]
      exact List.pairwise_iff_getElem.mp L.ordered i j i.isLt j.isLt hij
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  let Q (q : P.CorePoint) := (P.location q).1 ∈ B → ∃ i,
    P.coreCurve q.1 q.2.val = P.coreCurve (p i).1 (f i (P.location q).2)
  have exhaust := P.eventually_forall_corePoint_of_germ Q (z := z) (by
    intro q hq
    by_cases memq : q ∈ L.points
    · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp memq
      let i : Fin L.points.length := ⟨j,hj⟩
      filter_upwards [left i] with u hu h _
      refine ⟨i,?_⟩
      rw [P.location_corePointAt]
      refine (P.coreCurve_corePointAt (p i).1 u h).trans ?_
      exact congrArg (P.coreCurve (p i).1) hu.symm
    · filter_upwards [stable q hq] with u hu h hit
      rw [P.location_corePointAt] at hit
      exact (memq (hu.mp hit)).elim)
  filter_upwards [exhaust,eventually_all.mpr near,eventually_all.mpr inside,
    eventually_all.mpr fun i ↦ eventually_all.mpr (ordered i)] with w ex hw hb ho
  let g i := P.corePointAt (p i).1 (f i w) (hw i).2.1
  have loc i : P.location (g i) = pic i w := P.location_corePointAt ..
  have vel i : P.tangent (g i) = deriv (P.projectedCore (p i).1) (f i w) := P.tangent_corePointAt ..
  have reg i : (P.tangent (g i)).2 ≠ 0 := vel i ▸ (hw i).2.2.1
  let M : CutContext G w B := {
    points := List.ofFn g
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        rw [loc]
        exact ⟨(hw i).1,hb i⟩
      · rintro ⟨hq,hB⟩
        obtain ⟨i,he⟩ := ex q hq hB
        rw [hq] at he
        exact ⟨i,P.injective_corePoint ((P.coreCurve_corePointAt ..).trans he.symm)⟩
    ordered := List.pairwise_ofFn.mpr fun {i j} hij ↦ by
      change (P.location (g i)).1 < (P.location (g j)).1
      rw [loc,loc]
      exact ho i j hij
    regular := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact reg i }
  refine ⟨M,List.ext_getElem (by simp [M,colors]) ?_⟩
  intro j hj hj'
  simp only [M,colors,List.getElem_map,List.getElem_attach,List.getElem_ofFn]
  let i : Fin L.points.length := ⟨j,by simpa [colors] using hj'⟩
  change regularColor G (g i) _ = regularColor G (p i) _
  unfold regularColor
  rw [vel i,show (g i).1 = (p i).1 from rfl]
  exact if_congr (hw i).2.2.2 rfl rfl

end StandardProjection.CutContext
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Set Filter
open scoped Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
namespace CutContext

/-- Realize an ordered, exhaustive list of signed regular points as a cut. -/
private theorem exists_of_regularPoints {z : ℝ} {R : Set ℝ} (ps : List (RegularPoint G))
    (complete : ∀ p, (∃ q ∈ ps, Subtype.val q = p) ↔
      (G.surface.location p).2 = z ∧ (G.surface.location p).1 ∈ R)
    (ordered : ps.Pairwise fun a b ↦ (G.surface.location a.val).1 < (G.surface.location b.val).1) :
    ∃ M : CutContext G z R, M.colors = ps.map fun q ↦ regularColor G q.val q.property := by
  let M : CutContext G z R := {
    points := ps.map Subtype.val
    complete := fun p ↦ List.mem_map.trans (complete p)
    ordered := List.pairwise_map.mpr ordered
    regular := by
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact q.property }
  exact ⟨M,List.ext_getElem (by simp [M,colors]) (by
    intros
    simp only [M,colors,List.getElem_map,List.getElem_attach])⟩

/-- Assemble the two exterior cuts and the branches inside a closed window. -/
private theorem exists_glued {w a b : ℝ} (hab : a ≤ b) (L : CutContext G w (Iio a))
    (M : CutContext G w (Icc a b)) (R : CutContext G w (Ioi b)) :
    ∃ T : CutContext G w univ, T.colors = (L.colors ++ M.colors) ++ R.colors := by
  let x (q : RegularPoint G) := (G.surface.location q.val).1
  have get {A : Set ℝ} (K : CutContext G w A) {q : RegularPoint G}
      (hq : q ∈ K.regularPoints) := (K.complete _).mp ((K.mem_regularPoints q).mp hq)
  have ord {A : Set ℝ} (K : CutContext G w A) : K.regularPoints.Pairwise (fun p q ↦ x p < x q) := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_map (f := Subtype.val)).mp (show (K.points.attach.map Subtype.val).Pairwise _ by
      rw [List.attach_map_subtype_val]
      exact K.ordered)
  let ps := (L.regularPoints ++ M.regularPoints) ++ R.regularPoints
  have mem (q : RegularPoint G) :
      q ∈ ps ↔ q.val ∈ L.points ∨ q.val ∈ M.points ∨ q.val ∈ R.points := by
    simp [ps,mem_regularPoints]
  obtain ⟨T,hT⟩ := exists_of_regularPoints (z := w) (R := univ) ps (by
    intro p
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨?_,mem_univ _⟩
      rcases (mem q).mp hq with h | h | h
      · exact ((L.complete _).mp h).1
      · exact ((M.complete _).mp h).1
      · exact ((R.complete _).mp h).1
    · rintro ⟨hp,_⟩
      by_cases lo : (G.surface.location p).1 < a
      · have h := (L.complete p).mpr ⟨hp,lo⟩
        exact ⟨⟨p,L.regular p h⟩,(mem _).mpr (.inl h),rfl⟩
      by_cases hi : b < (G.surface.location p).1
      · have h := (R.complete p).mpr ⟨hp,hi⟩
        exact ⟨⟨p,R.regular p h⟩,(mem _).mpr (.inr (.inr h)),rfl⟩
      · have h := (M.complete p).mpr ⟨hp,le_of_not_gt lo,le_of_not_gt hi⟩
        exact ⟨⟨p,M.regular p h⟩,(mem _).mpr (.inr (.inl h)),rfl⟩) (by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨ord L,ord M,?_⟩,ord R,?_⟩
    · exact fun _ hu _ hv ↦ lt_of_lt_of_le (get L hu).2 (get M hv).2.1
    · intro u hu v hv
      obtain h | h := List.mem_append.mp hu
      · exact ((show x u < a from (get L h).2).trans_le hab).trans (get R hv).2
      · exact (get M h).2.2.trans_lt (get R hv).2)
  exact ⟨T,by simpa only [ps,List.map_append,colors_regularPoints] using hT⟩

/-- Membership in either exterior half-line persists if its endpoint misses the fiber. -/
private theorem eventually_exists_exterior {z a : ℝ} {A : Set ℝ} (L : CutContext G z A)
    (side : Base) (inter : ∀ p ∈ L.points, G.surface.InteriorParameter p)
    (gap : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      (G.surface.location p).1 ≠ a)
    (same : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      (p ∈ L.points ↔ (G.surface.location p).1 ∈ side.select (Iio a) (Ioi a))) :
    ∀ᶠ w in 𝓝 z, ∃ M : CutContext G w (side.select (Iio a) (Ioi a)), M.colors = L.colors := by
  apply L.eventually_exists_in_range inter
  intro p hp
  rw [same p hp]
  have cont := (G.surface.contDiff_projectedCore p.1).fst.continuous.continuousAt (x := p.2.val)
  rcases lt_or_gt_of_ne (gap p hp) with h | h
  · filter_upwards [cont.eventually_lt continuousAt_const h] with u hu
    cases side
    · exact iff_of_true hu h
    · exact iff_of_false hu.not_gt h.not_gt
  · filter_upwards [continuousAt_const.eventually_lt cont h] with u hu
    cases side
    · exact iff_of_false hu.not_gt h.not_gt
    · exact iff_of_true hu h

end CutContext
end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs
open CategoryTheory Set
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
namespace StandardProjection
variable {D : StandardProjection G}

/-- A strictly ordered list is determined by its membership predicate when its keys
take values in a linear order. Equal keys need not imply equal points off the list. -/
private theorem list_eq_of_ordered {α : Type*} {f : α → ℝ} {a b : List α}
    (ha : a.Pairwise (fun p q ↦ f p < f q)) (hb : b.Pairwise (fun p q ↦ f p < f q))
    (hm : ∀ p, p ∈ a ↔ p ∈ b) : a = b := by
  let r (p q : α) := f p < f q
  have : Std.Antisymm r := ⟨fun _ _ h k ↦ (lt_asymm h k).elim⟩
  have : Std.Irrefl r := ⟨fun p ↦ lt_irrefl (f p)⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) ha hb hm

private instance {z : ℝ} {R : Set ℝ} : Subsingleton (CutContext G z R) where
  allEq L M := by
    have he := list_eq_of_ordered L.ordered M.ordered fun p ↦
      (L.complete p).trans (M.complete p).symm
    cases L
    cases M
    congr

end StandardProjection
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Filter Set
open scoped ContDiff Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {z : ℝ} (L : CutContext G z univ)
namespace CutContext

/-- Near a regular cut through interior parameters, each nearby complete cut has the
same ordered list of signed colors. -/
private theorem eventually_exists_colors_eq
    (interiorParam : ∀ p ∈ L.points, G.surface.InteriorParameter p) :
    ∀ᶠ w in 𝓝 z, ∃ M : CutContext G w univ, M.colors = L.colors := by
  have sides (side : Base) :
      ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ, M.colors = L.colors := by
    rw [← L.colors_regularPoints]
    refine eventually_exists_cutContext_of_ordered_branches side L.regularPoints ?_ ?_
      (L.ordered_regularPoints side)
    · intro b hb
      have hp := (L.mem_regularPoints b).mp hb
      exact ⟨((L.complete _).mp hp).1,interiorParam _ hp⟩
    · intro q hq
      have hp := (L.complete q).mpr ⟨hq,mem_univ _⟩
      exact ⟨⟨q,L.regular q hp⟩,(L.mem_regularPoints _).mpr hp,rfl⟩
  have below := eventually_nhdsWithin_iff.mp (sides .bottom)
  have above := eventually_nhdsWithin_iff.mp (sides .top)
  filter_upwards [below,above] with w lo hi
  rcases lt_trichotomy w z with hw | rfl | hw
  · exact lo hw
  · exact ⟨L,rfl⟩
  · exact hi hw

end CutContext
variable {D : StandardProjection G}

/-- An interior height outside every coupon interval meets bands away from their bases. -/
private theorem interiorParameter_of_height_off_coupons {z : ℝ} (hz : z ∈ Ioo 0 1)
    (off : ∀ q, z ∉ Icc (D.frame q).bottom (D.frame q).top)
    (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = z) :
    G.surface.InteriorParameter p := by
  obtain ⟨b | a, u⟩ := p
  · let p : G.surface.CorePoint := ⟨.inl b, u⟩
    have away (e : Base) (h : u.val = e.coordinate) : False := by
      have hb : G.surface.coreCurve p.1 p.2 ∈ (G.surface.band b).base e := by
        refine ⟨1/2, by norm_num, ?_⟩
        change _ = (G.surface.band b).param (1/2, u.val)
        rw [h]
      rw [G.surface.base_eq] at hb
      cases port : G.surface.ends (b,e) with
      | input i =>
        rw [port] at hb
        exact hz.1.ne' (hp.symm.trans hb.2.2)
      | output i =>
        rw [port] at hb
        exact hz.2.ne (hp.symm.trans hb.2.2)
      | coupon q side i =>
        have ha : G.surface.AttachedAt p q := ⟨e,side,i,h,port⟩
        have hm := (D.coupon_contacts p q).mpr ha
        exact off q (hp ▸ hm.2)
    have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
    exact ⟨hu.1.lt_of_ne (fun h ↦ away .bottom h.symm), hu.2.lt_of_ne (away .top)⟩
  · trivial

/-- An event-free height in the open slab meets every band away from its bases. -/
private theorem interiorParameter_of_no_event {z : ℝ} (hz : z ∈ Ioo 0 1)
    (free : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D))
    (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = z) :
    G.surface.InteriorParameter p :=
  interiorParameter_of_height_off_coupons hz (fun q ↦ free (.coupon q) trivial) p hp

/-- An event-free line carries a complete regular cut. -/
private theorem IsGeneric.nonempty_cutContext_of_no_event (h : D.IsGeneric) {z : ℝ}
    (free : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D)) :
    Nonempty (CutContext G z univ) := by
  apply h.nonempty_cutContext
  · intro p hp _ ht
    rcases h.critical_extremum p ht with hm | hm
    · exact free (.minimum p) hm ⟨hp.le, hp.ge⟩
    · exact free (.maximum p) hm ⟨hp.le, hp.ge⟩
  · intro p hp q hq hx
    have hl : G.surface.location p = G.surface.location q := Prod.ext hx (hp.1.trans hq.1.symm)
    by_contra ne
    rcases lt_or_gt_of_ne (D.separated_depth p q ne hl) with hd | hd
    · exact free (.crossing p q) ⟨hl,hd⟩ ⟨hp.1.le, hp.1.ge⟩
    · exact free (.crossing q p) ⟨hl.symm,hd⟩ ⟨hq.1.le, hq.1.ge⟩

/-- The ordered colors agree at any two regular interior cuts with no intervening
event. For a coupon the entire height interval of its rectangle is excluded. -/
private theorem IsGeneric.colors_eq_of_no_event (h : D.IsGeneric) {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < a) (hb : b < 1)
    (free : ∀ w ∈ Icc a b, ∀ e : Event G, e.Occurs → w ∉ Icc (e.lower D) (e.upper D))
    (L : CutContext G a univ) (M : CutContext G b univ) : L.colors = M.colors := by
  let J := Icc a b
  let cut (u : J) := (h.nonempty_cutContext_of_no_event (free u u.property)).some
  let word (u : J) := (cut u).colors
  have constancy : IsLocallyConstant word := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have near := (cut u).eventually_exists_colors_eq (fun p hp ↦ interiorParameter_of_no_event
      ⟨ha.trans_le u.property.1, u.property.2.trans_lt hb⟩ (free u u.property) p
      (((cut u).complete p).mp hp).1)
    filter_upwards [((continuous_subtype_val (p := fun u ↦ u ∈ J)).continuousAt
      (x := u)).eventually near] with v ⟨V, hV⟩
    exact (congrArg CutContext.colors (Subsingleton.elim (cut v) V)).trans hV
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let lo : J := ⟨a, le_rfl, hab⟩
  let hi : J := ⟨b, hab, le_rfl⟩
  exact (congrArg CutContext.colors (Subsingleton.elim L (cut lo))).trans
    ((constancy.apply_eq_of_preconnectedSpace lo hi).trans
      (congrArg CutContext.colors (Subsingleton.elim (cut hi) M)))

end Turaev94.RibbonGraphs.StandardProjection
