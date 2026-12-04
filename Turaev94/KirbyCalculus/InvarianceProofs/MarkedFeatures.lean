/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.StrandMarking
public import Turaev94.KirbyCalculus.InvarianceProofs.StrandDuality

/-!
# Interpreting component marks in a geometric horizontal slice

A choice on each annulus determines the labeled directed surface. Its regular
branch lists are the pointwise interpretations of the marked lists. Each local
feature occurs at the same location and in the same surrounding contexts.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection SignedColor
open scoped StrandMark

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []}

/-- Original object represented by a piece number. -/
def originalStrandColor (G : ColoredRibbonSurface C [] []) (a : StrandMark G.surface.Strand) : C :=
  a.as.elim (𝟙_ C) (strandColor G)

/-- On a marked band we keep the original color and direction. -/
def annularStrandDuality (z : ∀ a, StrandDuality (G.annulusColor a)) :
    (k : StrandMark G.surface.Strand) → StrandDuality (originalStrandColor G k)
  | ⟨some (.inr a)⟩ => z a
  | ⟨some (.inl _)⟩ | ⟨none⟩ => .keep

namespace AnnularInterpretation

variable (z : ∀ a, StrandDuality (G.annulusColor a))

abbrev surface := G.changeAnnuli (fun i ↦ (z i).reversed) (fun i ↦ (z i).color)
abbrev drawing (D : StandardProjection G) :=
  D.changeAnnuli (fun i ↦ (z i).reversed) (fun i ↦ (z i).color)
abbrev point := changeAnnuliPoint (G := G) (fun i ↦ (z i).reversed) (fun i ↦ (z i).color)
abbrev read := StrandDuality.read (annularStrandDuality z)

private theorem signed_color {X : C} (choice : StrandDuality X) (inc : Bool) {v : ℝ} (hv : v ≠ 0) :
    (if 0 < (if inc ^^ choice.reversed then (1 : ℝ) else -1) * v then up choice.color else down choice.color) =
      (if 0 < (if inc then (1 : ℝ) else -1) * v then choice.upColor else choice.downColor) := by
  cases choice <;> cases inc <;> rcases hv.lt_or_gt with h | h <;>
    simp_all [StrandDuality.reversed, StrandDuality.color, StrandDuality.upColor, StrandDuality.downColor,
      not_lt_of_gt]

theorem regularColor_point (p : G.surface.CorePoint) (hp : (G.surface.tangent p).2 ≠ 0)
    (hq : ((surface z).surface.tangent (point z p)).2 ≠ 0) :
    regularColor (surface z) (point z p) hq = read z (regularColor (markedSurface G) p hp) := by
  rcases p with ⟨b | a,t⟩
  · unfold regularColor
    rw [tangent_changeAnnuliPoint]
    split <;> split <;> first | rfl | contradiction
  · unfold regularColor
    rw [tangent_changeAnnuliPoint, apply_ite (read z)]
    exact signed_color (z a) (G.surface.annulus a).increasing hp

/-- Carry the complete ordered list of ordinary branches to the new drawing. -/
def cut {x : ℝ} {R : Set ℝ} (L : CutContext (markedSurface G) x R) :
    CutContext (surface z) x R where
  points := L.points.map (point z)
  complete p := by
    obtain ⟨p,rfl⟩ := (point z).surjective p
    rw [List.mem_map_of_injective (point z).injective, location_changeAnnuliPoint]
    exact L.complete p
  ordered := by
    rw [List.pairwise_map]
    simpa only [location_changeAnnuliPoint] using L.ordered
  regular p hp := by
    obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hp
    rw [tangent_changeAnnuliPoint]
    exact L.regular p hmem

theorem colors_cut {x : ℝ} {R : Set ℝ} (L : CutContext (markedSurface G) x R) :
    (cut z L).colors = L.colors.map (read z) := by
  unfold CutContext.colors
  rw [List.map_map]
  apply List.ext_getElem
  · simp [cut]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_attach]
    have hi' : i < L.points.length := by simpa using hj
    simp only [cut, List.getElem_map, Function.comp_apply]
    exact regularColor_point z (L.points[i]'hi') _ _

/-- Read the same extremum, crossing, or coupon in the reoriented drawing. -/
def feature : LocalFeature (markedSurface G) → LocalFeature (surface z)
  | .crossing p q h hp hq => .crossing (point z p) (point z q)
      ((overcrossing_changeAnnuliPoint _ _ _ _).mpr h)
      (by rw [tangent_changeAnnuliPoint (G := G) _ _ p]; exact hp)
      (by rw [tangent_changeAnnuliPoint (G := G) _ _ q]; exact hq)
  | .minimum p h => .minimum (point z p) (by
      rcases p with ⟨_ | _,_⟩ <;> exact h)
  | .maximum p h => .maximum (point z p) (by
      rcases p with ⟨_ | _,_⟩ <;> exact h)
  | .coupon q => .coupon q

/-- Event labels are carried bijectively to the new drawing. -/
def eventEquiv : Event (markedSurface G) ≃ Event (surface z) :=
  (markEvent G).symm.trans (Event.changeAnnuli _ _)

theorem event_feature (e : LocalFeature (markedSurface G)) :
    (feature z e).event = eventEquiv z e.event := by cases e <;> rfl

theorem lower_event (D : StandardProjection G) (e : Event (markedSurface G)) :
    (eventEquiv z e).lower (drawing z D) = e.lower (markedDrawing G D) := by
  obtain ⟨e,rfl⟩ := (markEvent G).surjective e
  exact (by simpa only [eventEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using
    (Event.lower_changeAnnuli D _ _ e).trans (lower_markEvent G D e).symm)

theorem upper_event (D : StandardProjection G) (e : Event (markedSurface G)) :
    (eventEquiv z e).upper (drawing z D) = e.upper (markedDrawing G D) := by
  obtain ⟨e,rfl⟩ := (markEvent G).surjective e
  exact (by simpa only [eventEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using
    (Event.upper_changeAnnuli D _ _ e).trans (upper_markEvent G D e).symm)

theorem occurs_event (e : Event (markedSurface G)) :
    (eventEquiv z e).Occurs ↔ e.Occurs := by
  obtain ⟨e,rfl⟩ := (markEvent G).surjective e
  simpa only [eventEquiv, Equiv.trans_apply, Equiv.symm_apply_apply] using
    (Event.occurs_changeAnnuli _ _ e).trans (occurs_markEvent G e).symm

end AnnularInterpretation
end Turaev94.KirbyCalculus
