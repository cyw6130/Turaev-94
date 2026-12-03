/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.RegularSheets
public import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryFibers
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The order of regular branches on one side of a cut

At a transverse double point, the derivative of abscissa with respect to height
breaks the tie in abscissas. Above the crossing the slopes are in increasing
order and below it they are in decreasing order.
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
abbrev RegularPoint (G : ColoredRibbonSurface C s t) := {p : G.surface.CorePoint // (G.surface.tangent p).2 ≠ 0}

/-- The abscissa order near a level with regular branches, with first derivatives
distinguishing branches that meet at the level. -/
def precedes_on_side (G : ColoredRibbonSurface C s t) (side : Base) (p q : G.surface.CorePoint) : Prop :=
  (G.surface.location p).1 < (G.surface.location q).1 ∨
    (G.surface.location p).1 = (G.surface.location q).1 ∧
    side.select (G.surface.heightSlope q < G.surface.heightSlope p)
      (G.surface.heightSlope p < G.surface.heightSlope q)

/-- The signed colors of a complete ordered list of regular interior branches are
the colors of every sufficiently close regular cut on the indicated side. -/
theorem eventually_exists_cutContext_of_ordered_branches (side : Base) {z : ℝ}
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
def CutContext.regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R) : List (RegularPoint G) :=
  L.points.attach.map fun p ↦ ⟨p.val,L.regular p.val p.property⟩

theorem CutContext.mem_regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R)
    (p : RegularPoint G) : p ∈ L.regularPoints ↔ p.val ∈ L.points := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
    exact q.property
  · intro hp
    exact List.mem_map.mpr ⟨⟨p,hp⟩,List.mem_attach ..,Subtype.ext rfl⟩

theorem CutContext.ordered_regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R)
    (side : Base) : L.regularPoints.Pairwise fun p q ↦ precedes_on_side G side p.val q.val := by
  have h := (List.pairwise_map (f := Subtype.val)).mp (show (L.points.attach.map Subtype.val).Pairwise _
    by rw [List.attach_map_subtype_val]; exact L.ordered)
  exact List.pairwise_map.mpr (h.imp fun hp ↦ Or.inl hp)

theorem CutContext.colors_regularPoints {z : ℝ} {R : Set ℝ} (L : CutContext G z R) :
    L.regularPoints.map (fun p ↦ regularColor G p.val p.property) = L.colors := by
  simp only [CutContext.regularPoints,CutContext.colors,List.map_map,Function.comp_def]

end StandardProjection

end Turaev94.RibbonGraphs
