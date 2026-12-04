/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSlicing
public import Turaev94.RibbonGraphs.StripReconstruction.VerticalContexts
public import Turaev94.RibbonGraphs.Coupon
import Turaev94.RibbonGraphs.RealizationProofs.Coupon
import Turaev94.RibbonGraphs.Soundness.SingleEvent
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Reconstruction of retimed elementary coupons

After any collared change of height, the incident bands still miss the
entire open interval between the coupon bases. The middle cut thus gives
empty side contexts even for nonlinear changes of height.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ElementaryCoupon

open Set CategoryTheory StandardProjection HeightShift RibbonWord

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t)

private theorem core_outside_coupon (p : (coloredSurface s t f).surface.CorePoint) :
    ((coloredSurface s t f).surface.location p).2 ≤ 1/3 ∨
      2/3 ≤ ((coloredSurface s t f).surface.location p).2 := by
  obtain ⟨i | a, z⟩ := p
  · change Fin (s.length + t.length) at i
    change ((boxes (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length)).point (1/2,z.val)).2.2 ≤ _ ∨
      _ ≤ ((boxes (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length)).point (1/2,z.val)).2.2
    rw [FlatBox.point_apply]
    have hz : z.val ∈ Icc (0:ℝ) 1 := z.property
    cases (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length) with
    | inl i => left; change (0:ℝ) + (1/3-0)*z.val ≤ 1/3; linarith only [hz.2]
    | inr j => right; change (2/3:ℝ) ≤ 2/3 + (1-2/3)*z.val; linarith only [hz.1]
  · exact a.elim0

private theorem retimed_context (I : Deformation) :
    let G := coloredSurface s t f
    let P := I.projection G (projection f)
    let F : LocalFeature (I.graph G) := .coupon (0 : Fin 1)
    ∀ p : (I.graph G).surface.CorePoint,
      ((I.graph G).surface.location p).2 = (F.event.lower P + F.event.upper P)/2 →
      ((I.graph G).surface.location p).1 ∈ Icc (F.event.left P) (F.event.right P) := by
  intro G P F p hz
  obtain ⟨p, rfl⟩ := (I.points G).surjective p
  rw [I.location] at hz
  change I.heightMap (G.surface.location p).2 = (I.heightMap (1/3) + I.heightMap (2/3))/2 at hz
  have lt := I.strictMono (by norm_num : (1/3:ℝ) < 2/3)
  rcases core_outside_coupon f p with h | h
  · exact False.elim (by linarith only [hz, lt, I.strictMono.monotone h])
  · exact False.elim (by linarith only [hz, lt, I.strictMono.monotone h])

private theorem retimed_single (I : Deformation) :
    let G := coloredSurface s t f
    ∀ a : Event (I.graph G), a.Occurs → a = Event.coupon (0 : Fin 1) := by
  intro G a ha
  obtain ⟨a, rfl⟩ := (I.events G).surjective a
  exact congrArg (I.events G) (event_eq_coupon f a ((I.event_occurs G a).mp ha))

/-- Every complete slicing of an elementary coupon of arbitrary arity after
a collared height deformation realizes its literal word. -/
theorem realization_eq_evalInGeom_retimed (M : RibbonGraphCategoryData C) (I : Deformation)
    {D : StandardProjection (I.graph (coloredSurface s t f))} (d : D.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same s t).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  let G := coloredSurface s t f
  let P := I.projection G (projection f)
  let F : LocalFeature (I.graph G) := .coupon (0 : Fin 1)
  have ctx := retimed_context f I
  have single := retimed_single f I
  let e := SlicedProjection.single (I.generic G (projection f) (projection_isGeneric f))
    (HorizontalSlice.ofFeature P F ctx) ((List.append_nil _).trans (lowerColors s t 0))
    ((List.append_nil _).trans (upperColors s t 0)) single
  have original := SlicedProjection.evalInGeom_single (R := RibbonGraphCat C) (fun s ↦ s)
    M.same M.append M.unit (fun x ↦ (M.unitors x).1) (fun x ↦ (M.unitors x).2)
    (projection_isGeneric f) (.coupon (0 : Fin 1)) (coupon_context f)
    (lowerColors s t 0) (upperColors s t 0) (event_eq_coupon f)
  have moved := SlicedProjection.evalInGeom_single (R := RibbonGraphCat C) (fun s ↦ s)
    M.same M.append M.unit (fun x ↦ (M.unitors x).1) (fun x ↦ (M.unitors x).2)
    (I.generic G (projection f) (projection_isGeneric f)) F ctx
    (lowerColors s t 0) (upperColors s t 0) single
  have same : d.realization = (slicing f).realization :=
    (I.ambientIsotopic_mapColoredSurface G I.collared).isotopyClass_eq.symm
  rw [d.readWord_eq e, same]
  exact (evalInGeom_readWord (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append M.unit
    (fun x ↦ (M.unitors x).1) (fun x ↦ (M.unitors x).2) f (slicing f)).symm.trans
      (original.trans moved.symm)

/-- A retimed elementary coupon reconstructs between vertical neighbors for
every placement with an intermediate standard projection. -/
theorem realization_eq_evalInGeom_retimed_contexts (M : RibbonGraphCategoryData C) (I : Deformation)
    (l r : List (SignedColor C))
    (P : LateralPlacement (verticalTangle l).val.surface (I.graph (coloredSurface s t f)).surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val)
      (H := I.graph (coloredSurface s t f))).surface (verticalTangle r).val.surface)
    (E : StandardProjection (P.coloredSurface (G := (verticalTangle l).val)
      (H := I.graph (coloredSurface s t f))))
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  let G := coloredSurface s t f
  have label {a b : List (SignedColor C)} (ha : a = s) (hb : b = t) :
      (⟨a,b,.ofGenerator (.coupon (eqToHom (congrArg boundaryObject ha) ≫ f ≫
          eqToHom (congrArg boundaryObject hb.symm)))⟩ :
        (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b) =
          ⟨s,t,.ofGenerator (.coupon f)⟩ := by
    subst a b
    simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
  apply d.realization_eq_evalInGeom_vertical_contexts (D := I.projection G (projection f))
    M l r P Q E (.coupon (0 : Fin 1)) (retimed_context f I) (retimed_single f I) (.ofGenerator (.coupon f))
  · exact (I.feature_read G (.coupon (0 : Fin 1))).trans
      (label (lowerColors s t 0) (upperColors s t 0))
  · exact congrArg (cast (M.same _ _).symm) (I.ambientIsotopic_mapColoredSurface G I.collared).isotopyClass_eq.symm

end Turaev94.RibbonGraphs.ElementaryCoupon
