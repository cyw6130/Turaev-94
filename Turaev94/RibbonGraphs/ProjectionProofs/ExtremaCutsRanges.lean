/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.ExtremaCutsRegular

/-!
# Splitting a cut into three horizontal ranges

A left cut, a closed middle cut and a right cut concatenate in geometric
order. Away from the two dividing abscissae the exterior cut lists persist
through neighboring heights.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

namespace CutContext

/-- Realize an ordered, exhaustive list of signed regular points as a cut. -/
theorem exists_of_regularPoints {z : ℝ} {R : Set ℝ} (ps : List (RegularPoint G))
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
theorem exists_glued {w a b : ℝ} (hab : a ≤ b) (L : CutContext G w (Iio a))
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
theorem eventually_exists_exterior {z a : ℝ} {A : Set ℝ} (L : CutContext G z A)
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
