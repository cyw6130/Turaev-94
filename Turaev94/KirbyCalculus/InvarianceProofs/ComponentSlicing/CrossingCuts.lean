/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.CutFibers
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.InverseBranches
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.OrderedCuts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.List.OfFn

/-!
# Crossing cuts and assembly of adjacent strips

The cuts on either side of a crossing are read from its slopes. One-sided cuts glue to a complete slicing.

The private lemmas are taken from the generic slicing proof at commit
`1b209bc`, restricted to the dependencies of the component-marked slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Filter Set
open scoped Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem eventually_cut_two (side : Base) {z center x : ℝ} (mid : center = z)
    (L : CutContext G center (Iio x)) (R : CutContext G center (Ioi x))
    (a b : RegularPoint G) (ha : G.surface.location a.val = (x,z))
    (hb : G.surface.location b.val = (x,z)) (order : precedes_on_side G side a.val b.val)
    (two : ∀ p, G.surface.location p = (x,z) → p = a.val ∨ p = b.val)
    (inter : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z → G.surface.InteriorParameter p) :
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ,
      M.colors = (L.colors ++ [regularColor G a.val a.property,regularColor G b.val b.property]) ++
        R.colors := by
  subst center
  let pts := (L.regularPoints ++ [a,b]) ++ R.regularPoints
  have mem (u : RegularPoint G) : u ∈ pts ↔ u.val ∈ L.points ∨ u = a ∨ u = b ∨ u.val ∈ R.points := by
    simp [pts,L.mem_regularPoints,R.mem_regularPoints]
  have left {u : RegularPoint G} (hu : u ∈ L.regularPoints) := (L.complete _).mp ((L.mem_regularPoints _).mp hu)
  have right {u : RegularPoint G} (hu : u ∈ R.regularPoints) := (R.complete _).mp ((R.mem_regularPoints _).mp hu)
  have level (u : RegularPoint G) (hu : u ∈ pts) : (G.surface.location u.val).2 = z := by
    rcases (mem u).mp hu with hl | rfl | rfl | hr
    · exact ((L.complete _).mp hl).1
    · exact congrArg Prod.snd ha
    · exact congrArg Prod.snd hb
    · exact ((R.complete _).mp hr).1
  have cover (q : G.surface.CorePoint) (hq : (G.surface.location q).2 = z) :
      ∃ u ∈ pts, u.val = q := by
    rcases lt_trichotomy (G.surface.location q).1 x with hl | he | hr
    · have h := (L.complete _).mpr ⟨hq,hl⟩
      exact ⟨⟨q,L.regular q h⟩,(mem _).mpr (.inl h),rfl⟩
    · rcases two q (Prod.ext he hq) with rfl | rfl
      · exact ⟨a,(mem _).mpr (.inr (.inl rfl)),rfl⟩
      · exact ⟨b,(mem _).mpr (.inr (.inr (.inl rfl))),rfl⟩
    · have h := (R.complete _).mpr ⟨hq,hr⟩
      exact ⟨⟨q,R.regular q h⟩,(mem _).mpr (.inr (.inr (.inr h))),rfl⟩
  have ord : pts.Pairwise fun u v ↦ precedes_on_side G side u.val v.val := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨L.ordered_regularPoints side,by simpa using order,?_⟩,
      R.ordered_regularPoints side,?_⟩
    · intro u hu v hv
      obtain rfl | rfl : v = a ∨ v = b := by simpa using hv
      · exact Or.inl ((left hu).2.trans_eq (congrArg Prod.fst ha).symm)
      · exact Or.inl ((left hu).2.trans_eq (congrArg Prod.fst hb).symm)
    · intro u hu v hv
      rcases List.mem_append.mp hu with hl | hm
      · exact Or.inl ((left hl).2.trans (right hv).2)
      · obtain rfl | rfl : u = a ∨ u = b := by simpa using hm
        · exact Or.inl ((congrArg Prod.fst ha).trans_lt (right hv).2)
        · exact Or.inl ((congrArg Prod.fst hb).trans_lt (right hv).2)
  filter_upwards [eventually_exists_cutContext_of_ordered_branches side pts
    (fun u hu ↦ ⟨level u hu,inter _ (level u hu)⟩) cover ord] with w ⟨M,hM⟩
  exact ⟨M,by simpa only [pts,List.map_append,List.map_cons,List.map_nil,CutContext.colors_regularPoints]
    using hM⟩

/-- The complete cut on each side of a crossing agrees with the corresponding
boundary of the generator read by its horizontal slice. -/
private theorem IsGeneric.eventually_exists_cutContext_crossing (hg : D.IsGeneric) (S : HorizontalSlice D)
    {p q : G.surface.CorePoint} (he : S.feature.event = .crossing p q) (side : Base) :
    let z := (G.surface.location p).2
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ L : CutContext G w univ,
      L.colors = side.select S.bottom S.top := by
  obtain ⟨F,L,R⟩ := S
  cases F with
  | crossing a b hc hp hq =>
    cases he
    let a : RegularPoint G := ⟨_,hp⟩
    let b : RegularPoint G := ⟨_,hq⟩
    let z := (G.surface.location a.val).2
    let x := (G.surface.location a.val).1
    have mid : (z+z)/2 = z := by ring
    have bLoc : G.surface.location b.val = (x,z) := hc.1.symm
    have two (r : G.surface.CorePoint) := D.double_points _ _ r hc
    have hz : z ∈ Ioo 0 1 := G.surface.core_height_interior (D.interior_crossings _ _ hc).1
    have inter := interiorParameter_of_height_off_coupons (D := D) hz (fun c hit ↦ by
      have contra := hg.eq_of_height_mem (e := .crossing a.val b.val) hc (f := .coupon c) trivial
        (show z ∈ Icc _ _ from ⟨le_rfl,le_rfl⟩) hit
      cases contra)
    have ne : G.surface.heightSlope a.val ≠ G.surface.heightSlope b.val := by
      intro eq
      have cross := (div_eq_div_iff hp hq).mp eq
      apply D.transverse _ _ hc
      exact sub_eq_zero.mpr (cross.trans (mul_comm ..))
    have getAB (side : Base) (h : side.select (G.surface.heightSlope b.val < G.surface.heightSlope a.val)
        (G.surface.heightSlope a.val < G.surface.heightSlope b.val)) :=
      eventually_cut_two side mid L R a b rfl bLoc (.inr ⟨(congrArg Prod.fst hc.1),h⟩) two inter
    have getBA (side : Base) (h : side.select (G.surface.heightSlope a.val < G.surface.heightSlope b.val)
        (G.surface.heightSlope b.val < G.surface.heightSlope a.val)) :=
      eventually_cut_two side mid L R b a bLoc rfl (.inr ⟨(congrArg Prod.fst hc.1).symm,h⟩)
        (fun r hr ↦ (two r hr).symm) inter
    let A := regularColor G p hp
    let B := regularColor G q hq
    rcases lt_or_gt_of_ne ne with h | h
    · have read : (LocalFeature.crossing p q hc hp hq).read =
          ⟨[B,A],[A,B],RibbonWord.crossing .neg B A⟩ := by
        dsimp only [LocalFeature.read]
        split
        · rename_i impossible
          exact (h.not_gt impossible).elim
        · rfl
      cases side <;> dsimp only [Base.select,HorizontalSlice.bottom,HorizontalSlice.top] <;> rw [read]
      · exact getBA .bottom h
      · exact getAB .top h
    · have read : (LocalFeature.crossing p q hc hp hq).read =
          ⟨[A,B],[B,A],RibbonWord.crossing .pos A B⟩ := by
        dsimp only [LocalFeature.read]
        split
        · rfl
        · rename_i impossible
          exact (impossible h).elim
      cases side <;> dsimp only [Base.select,HorizontalSlice.bottom,HorizontalSlice.top] <;> rw [read]
      · exact getAB .bottom h
      · exact getBA .top h
  | minimum _ _ | maximum _ _ | coupon _ => cases he

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Glue an ordered list along its actual signed cuts, including the two exterior cuts. -/
private theorem exists_slices_of_matching_cuts {a b : List (SignedColor C)} (L : List (HorizontalSlice D))
    (hm : a :: L.map HorizontalSlice.top = L.map HorizontalSlice.bottom ++ [b]) :
    ∃ v : Slices D a b, v.events = L.map (fun S ↦ S.feature.event) := by
  induction L generalizing a with
  | nil =>
    obtain rfl : a = b := (List.cons.inj hm).1
    exact ⟨.vertical _,rfl⟩
  | cons S L ih =>
    obtain ⟨rfl, h⟩ := List.cons.inj hm
    obtain ⟨v,hv⟩ := ih h
    exact ⟨.step S v, congrArg (S.feature.event :: ·) hv⟩

/-- A generic list covering the geometric events gives a complete slicing once the
successive top and bottom cuts agree. -/
private theorem nonempty_slicedProjection_of_matching_cuts (hg : D.IsGeneric)
    (L : List (HorizontalSlice D))
    (hc : ∀ e : Event G, e ∈ L.map (fun S ↦ S.feature.event) ↔ e.Occurs)
    (ho : L.Pairwise fun S T ↦ S.feature.event.upper D < T.feature.event.lower D)
    (hm : s :: L.map HorizontalSlice.top = L.map HorizontalSlice.bottom ++ [t]) :
    Nonempty D.SlicedProjection := by
  obtain ⟨v,hv⟩ := exists_slices_of_matching_cuts L hm
  exact ⟨⟨hg,v,fun e ↦ hv ▸ hc e,hv ▸ List.pairwise_map.mpr ho⟩⟩

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs
open Filter Set CategoryTheory
open scoped Topology

private theorem eventually_mem_parameter_interval {f : ℝ → ℝ} {d : ℝ} (side e : Base)
    (hd : HasDerivAt f d side.coordinate) (hne : d ≠ 0) (hs : 0 < d ↔ e = side)
    (hf : f side.coordinate = e.coordinate) :
    ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] side.coordinate, f w ∈ Icc 0 1 := by
  have slope_sign : ∀ᶠ w in 𝓝[≠] side.coordinate,
      (0 < slope f side.coordinate w ↔ e = side) ∧ slope f side.coordinate w ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hd.tendsto_slope.eventually (gt_mem_nhds h)] with w hw
      exact ⟨iff_of_false (not_lt_of_ge hw.le) (fun he ↦ h.not_gt (hs.mpr he)),hw.ne⟩
    · filter_upwards [hd.tendsto_slope.eventually (lt_mem_nhds h)] with w hw
      exact ⟨iff_of_true hw (hs.mp h),hw.ne'⟩
  have bound : ∀ᶠ w in 𝓝 side.coordinate,
      e.coordinate - 1 < f w ∧ f w < e.coordinate + 1 :=
    (continuousAt_const.eventually_lt hd.continuousAt (by rw [hf]; linarith)).and
      (hd.continuousAt.eventually_lt continuousAt_const (by rw [hf]; linarith))
  filter_upwards [(eventually_nhdsWithin_iff.mp slope_sign).filter_mono nhdsWithin_le_nhds,
    bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w sign hb hw
  by_cases he : w = side.coordinate
  · rw [he, hf]
    cases e <;> norm_num [Base.coordinate]
  have h := sign he
  rw [slope_def_field, hf] at h
  cases side <;> cases e <;>
    norm_num [Base.coordinate, mem_Icc, div_pos_iff, div_ne_zero_iff] at h hb he hw ⊢ <;>
    grind

namespace RibbonSurface
variable {k l : ℕ} (G : RibbonSurface k l)

/-- A height inverse through a free port, with its one-sided parameter bound. -/
private theorem exists_freeCorePoint_height_inverse (side : Base) (i : Fin (side.select k l)) :
    let p := G.freeCorePoint side i
    let z := side.coordinate
    let h := G.heightFunction p.1
    ∃ f : ℝ → ℝ, ContinuousAt f z ∧ f z = p.2.val ∧
      (∀ᶠ u in 𝓝 p.2.val, f (h u) = u) ∧
      (∀ᶠ w in 𝓝 z, h (f w) = w) ∧ ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] z, f w ∈ Icc 0 1 := by
  let p := G.freeCorePoint side i
  let e := (G.ends.symm (G.freePort side i)).2
  let h := G.heightFunction p.1
  have hz : h e.coordinate = side.coordinate := (G.freeCorePoint_mem_standardInterval side i).2.2
  have dh : HasStrictDerivAt h (deriv h e.coordinate) e.coordinate :=
    (G.contDiff_projectedCore p.1).snd.hasStrictDerivAt (by decide)
  have reg := G.freeCorePoint_tangent side i
  change (G.tangent p).2 ≠ 0 ∧ (0 < (G.tangent p).2 ↔ e = side) at reg
  rw [← G.deriv_heightFunction] at reg
  let f := dh.localInverse _ _ _ reg.1
  have df : HasDerivAt f (deriv h e.coordinate)⁻¹ side.coordinate :=
    hz ▸ (dh.to_localInverse reg.1).hasDerivAt
  have left := dh.eventually_left_inverse reg.1
  have fz : f side.coordinate = e.coordinate := hz ▸ left.self_of_nhds
  exact ⟨f,df.continuousAt,fz,left,hz ▸ dh.eventually_right_inverse reg.1,
    eventually_mem_parameter_interval side e df (inv_ne_zero reg.1)
      (inv_pos.trans reg.2) fz⟩

end RibbonSurface
namespace StandardProjection
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- The tangent sign at a free end agrees with the incidence convention of the coloring. -/
private theorem regularColor_freeCorePoint (side : Base) (i : Fin (side.select s.length t.length)) :
    regularColor G (G.surface.freeCorePoint side i) (G.surface.freeCorePoint_tangent side i).1 =
      G.surface.signedColor G.bandColor (G.surface.freePort side i) := by
  have ⟨hr,hs⟩ := G.surface.freeCorePoint_tangent side i
  unfold regularColor RibbonSurface.signedColor
  unfold RibbonSurface.freeCorePoint at *
  generalize G.surface.ends.symm (G.surface.freePort side i) = a at *
  obtain ⟨b,e⟩ := a
  let v := (G.surface.tangent (G.surface.endCorePoint (b,e))).2
  change 0 < v ↔ e = side at hs
  change v ≠ 0 at hr
  change (if 0 < G.surface.direction (.inl b) * v then SignedColor.up (G.bandColor b)
    else .down (G.bandColor b)) = _
  rcases lt_or_gt_of_ne hr with hn | hp <;>
    cases side <;> cases e <;> cases hb : (G.surface.band b).start <;>
    simp_all [RibbonSurface.direction, RibbonSurface.freePort] <;> linarith

end StandardProjection
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs
open Set Filter CategoryTheory
open scoped Topology
namespace RibbonSurface
variable {k l : ℕ} (G : RibbonSurface k l)

private theorem freeCorePoint_strictMono (side : Base) :
    StrictMono fun i ↦ (G.location (G.freeCorePoint side i)).1 := by
  intro i j hij
  have lo := (G.freeCorePoint_mem_standardInterval side i).1.2
  have hi := (G.freeCorePoint_mem_standardInterval side j).1.1
  have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  change (G.location (G.freeCorePoint side i)).1 ≤ _ at lo
  change _ ≤ (G.location (G.freeCorePoint side j)).1 at hi
  linarith only [lo,hi,hstep]

end RibbonSurface
namespace StandardProjection
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- Every sufficiently close cut on the slab side of a boundary plane exists and
reads exactly its prescribed signed boundary word. -/
private theorem eventually_exists_cutContext_boundary (side : Base) :
    ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] side.coordinate,
      ∃ L : CutContext G w univ, L.colors = side.select s t := by
  let P := G.surface
  let n := side.select s.length t.length
  let p := P.freeCorePoint side
  let z := side.coordinate
  choose f cont fz left right adm using P.exists_freeCorePoint_height_inverse side
  let x (i : Fin n) (w : ℝ) := (P.projectedCore (p i).1 (f i w)).1
  have cx (i : Fin n) : ContinuousAt (x i) z :=
    (P.contDiff_projectedCore _).fst.continuous.continuousAt.comp (cont i)
  have ord (i j : Fin n) : ∀ᶠ w in 𝓝 z, i < j → x i w < x j w := by
    by_cases hij : i < j
    · have h : x i z < x j z := by
        dsimp only [x,z]
        rw [fz, fz]
        exact P.freeCorePoint_strictMono side hij
      exact ((cx i).eventually_lt (cx j) h).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  let v (i : Fin n) w := deriv (P.heightFunction (p i).1) (f i w)
  have vz (i : Fin n) : v i z = (P.tangent (p i)).2 := by
    dsimp only [v,z]
    rw [fz]
    exact P.deriv_heightFunction _
  have sign (i : Fin n) : ∀ᶠ w in 𝓝 z, v i w ≠ 0 ∧
      (0 < P.direction (p i).1 * v i w ↔ 0 < P.direction (p i).1 * (P.tangent (p i)).2) := by
    let d := P.direction (p i).1
    have cv : ContinuousAt (v i) z := ((P.contDiff_projectedCore _).snd.continuous_deriv
      (by simp)).continuousAt.comp (cont i)
    have reg := (P.freeCorePoint_tangent side i).1
    have cd : ContinuousAt (fun w ↦ d * v i w) z := continuousAt_const.mul cv
    have dn : d ≠ 0 := by
      change (if _ then (1 : ℝ) else -1) ≠ 0
      split <;> norm_num
    have stable : ∀ᶠ w in 𝓝 z, (0 < d * v i w ↔ 0 < d * v i z) := by
      rcases lt_or_gt_of_ne (mul_ne_zero dn ((vz i) ▸ reg)) with h | h
      · exact (cd.eventually_lt continuousAt_const h).mono fun _ hw ↦
          iff_of_false hw.not_gt h.not_gt
      · exact (continuousAt_const.eventually_lt cd h).mono fun _ hw ↦ iff_of_true hw h
    rw [vz i] at stable
    exact (cv.eventually_ne ((vz i) ▸ reg)).and stable
  have exhaust := P.eventually_height_branches_exhaust p (P.exists_freeCorePoint_eq_of_height_eq side) f left
  have near := exhaust.and
    ((eventually_all.mpr right).and ((eventually_all.mpr sign).and
      (eventually_all.mpr fun i ↦ eventually_all.mpr (ord i))))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, eventually_all.mpr adm]
    with w ⟨exhaust,hr,hs,ho⟩ ha
  let g (i : Fin n) : P.CorePoint := ⟨(p i).1, f i w, ha i⟩
  have reg (i : Fin n) : (P.tangent (g i)).2 ≠ 0 :=
    (P.deriv_heightFunction (g i)) ▸ (hs i).1
  let L : CutContext G w univ := {
    points := List.ofFn g
    ordered := List.pairwise_ofFn.mpr fun {i j} ↦ ho i j
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨hr i,mem_univ _⟩
      · rintro ⟨hq,_⟩
        obtain ⟨i,hi⟩ := exhaust q hq
        exact ⟨i,P.injective_corePoint hi.symm⟩
    regular := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact reg i }
  have color (i : Fin n) : regularColor G (g i) (reg i) =
      P.signedColor G.bandColor (P.freePort side i) := by
    rw [← regularColor_freeCorePoint G side i]
    unfold regularColor
    exact if_congr ((P.deriv_heightFunction (g i)) ▸ (hs i).2) rfl rfl
  refine ⟨L,?_⟩
  have read : L.colors = List.ofFn (fun i ↦ P.signedColor G.bandColor (P.freePort side i)) := by
    apply List.ext_getElem
    · simp [L,CutContext.colors,n]
    · intro j hj hj'
      simp only [L,CutContext.colors,List.getElem_map,List.getElem_attach,List.getElem_ofFn]
      exact color _
  rw [read]
  cases side with
  | bottom => exact (congrArg List.ofFn (funext G.input_colors)).trans List.ofFn_getElem
  | top => exact (congrArg List.ofFn (funext G.output_colors)).trans List.ofFn_getElem

end StandardProjection
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Filter Set
open scoped Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem Event.bounds_in_open_slab (e : Event G) (he : e.Occurs) :
    0 < e.lower D ∧ e.upper D < 1 := by
  cases e with
  | minimum p | maximum p => exact G.surface.core_height_interior he.1
  | crossing p q => exact G.surface.core_height_interior (D.interior_crossings p q he).1
  | coupon q =>
    let F := D.frame q
    have interior (z : ℝ) (hz : z ∈ Icc F.bottom F.top) : z ∈ Ioo 0 1 := by
      apply G.surface.coupon_interior q (p := (F.left,F.depth,z))
      rw [(D.flat q).1]
      exact ⟨⟨⟨le_rfl,F.width_pos.le⟩,hz⟩,rfl⟩
    exact ⟨(interior _ ⟨le_rfl,F.height_pos.le⟩).1,(interior _ ⟨F.height_pos.le,le_rfl⟩).2⟩

private theorem colors_eq_across_gap (hg : D.IsGeneric) {a b : ℝ} (lo : 0 ≤ a)
    (lt : a < b) (hi : b ≤ 1) {u v : List (SignedColor C)}
    (ha : ∀ᶠ z in 𝓝[>] a, ∃ M : CutContext G z univ, M.colors = u)
    (hb : ∀ᶠ z in 𝓝[<] b, ∃ M : CutContext G z univ, M.colors = v)
    (free : ∀ e : Event G, e.Occurs → e.upper D ≤ a ∨ b ≤ e.lower D) : u = v := by
  obtain ⟨c,hac,hcb⟩ := exists_between lt
  have hx' : ∀ᶠ w in 𝓝[>] a, w ∈ Ioo a c := Ioo_mem_nhdsGT hac
  have hy' : ∀ᶠ w in 𝓝[<] b, w ∈ Ioo c b := Ioo_mem_nhdsLT hcb
  obtain ⟨x,hx,L,hl⟩ := (hx'.and ha).exists
  obtain ⟨y,hy,M,hm⟩ := (hy'.and hb).exists
  apply hl.symm.trans (Eq.trans _ hm)
  apply hg.colors_eq_of_no_event (hx.2.trans hy.1).le (lo.trans_lt hx.1) (hy.2.trans_le hi) _ L M
  intro z hz e he hit
  rcases free e he with low | high
  · exact (low.trans_lt hx.1).not_ge (hz.1.trans hit.2)
  · exact (hy.2.trans_le high).not_ge (hit.1.trans hz.2)

/-- Existence of matching one-sided cuts at each singular event suffices to slice
a generic standard projection, including the case where its event set is empty. -/
private theorem IsGeneric.nonempty_slicedProjection_of_one_sided_cuts (hg : D.IsGeneric)
    (cuts : ∀ (S : HorizontalSlice D) (side : Base),
      ∀ᶠ w in 𝓝[side.select (Iio (S.feature.event.lower D)) (Ioi (S.feature.event.upper D))]
        (side.select (S.feature.event.lower D) (S.feature.event.upper D)),
        ∃ M : CutContext G w univ, M.colors = side.select S.bottom S.top) :
    Nonempty D.SlicedProjection := by
  obtain ⟨L,complete,ordered⟩ := hg.exists_ordered_horizontalSlices
  apply nonempty_slicedProjection_of_matching_cuts hg L complete ordered
  have matchCuts (K : List (HorizontalSlice D))
      (order : K.Pairwise fun S T ↦ S.feature.event.upper D < T.feature.event.lower D)
      (a : ℝ) (u : List (SignedColor C)) (ha : 0 ≤ a) (ha' : a < 1)
      (before : ∀ S ∈ K, a < S.feature.event.lower D)
      (cover : ∀ e : Event G, e.Occurs → e.upper D ≤ a ∨ ∃ S ∈ K, S.feature.event = e)
      (previous : ∀ᶠ w in 𝓝[>] a, ∃ M : CutContext G w univ, M.colors = u) :
      u :: K.map HorizontalSlice.top = K.map HorizontalSlice.bottom ++ [t] := by
    induction K generalizing a u with
    | nil =>
      have top : ∀ᶠ w in 𝓝[<] (1 : ℝ), ∃ M : CutContext G w univ, M.colors = t := by
        have bound := eventually_nhdsWithin_iff.mp (eventually_exists_cutContext_boundary G .top)
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)),bound.filter_mono nhdsWithin_le_nhds]
          with w hw hb
        exact hb ⟨hw.1.le,hw.2.le⟩
      have eq := colors_eq_across_gap hg ha ha' le_rfl previous top (fun e he ↦
        (cover e he).imp_right (by rintro ⟨S,hS,_⟩; exact (List.not_mem_nil hS).elim))
      exact congrArg (fun v ↦ [v]) eq
    | cons S K ih =>
      have first := before S List.mem_cons_self
      have later := (List.pairwise_cons.mp order).1
      have mate := colors_eq_across_gap hg ha first
        (S.feature.event.lower_le_upper D |>.trans (S.feature.event.bounds_in_open_slab S.feature.occurs).2.le)
        previous (cuts S .bottom) (fun e he ↦ (cover e he).imp_right (by
          rintro ⟨T,hT,rfl⟩
          obtain rfl | hT := List.mem_cons.mp hT
          · exact le_rfl
          · exact (S.feature.event.lower_le_upper D).trans (later _ hT).le))
      have a_le := first.le.trans (S.feature.event.lower_le_upper D)
      have tail := ih (List.pairwise_cons.mp order).2 _ S.top (ha.trans a_le)
        (S.feature.event.bounds_in_open_slab S.feature.occurs).2 later (by
          intro e he
          rcases cover e he with low | ⟨T,hT,rfl⟩
          · exact Or.inl (low.trans a_le)
          · obtain rfl | hT := List.mem_cons.mp hT
            · exact Or.inl le_rfl
            · exact Or.inr ⟨T,hT,rfl⟩) (cuts S .top)
      exact congrArg₂ List.cons mate tail
  apply matchCuts L ordered 0 s le_rfl zero_lt_one
    (fun S _ ↦ (S.feature.event.bounds_in_open_slab S.feature.occurs).1)
    (fun e he ↦ Or.inr (List.mem_map.mp ((complete e).mpr he)))
  have bound := eventually_nhdsWithin_iff.mp (eventually_exists_cutContext_boundary G .bottom)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)),bound.filter_mono nhdsWithin_le_nhds]
    with w hw hb
  exact hb ⟨hw.1.le,hw.2.le⟩

end Turaev94.RibbonGraphs.StandardProjection
