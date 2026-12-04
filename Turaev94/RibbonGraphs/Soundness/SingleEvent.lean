/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.MonoidalLaws
public import Turaev94.RibbonGraphs.RealizationProofs.SingleSlice
public import Turaev94.RibbonGraphs.RealizationProofs.Crossing
import Turaev94.RibbonGraphs.RealizationProofs.Coupon
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Geometric evaluation of one isolated event

An event with empty side contexts evaluates to its local word. For the
standard downward crossings, mixed Z crossings and flat colored coupons this
identifies the evaluation of every slicing of the model with the isotopy
class of that model.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set RibbonWord StandardProjection

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R : Type*} [Category.{max u v} R] [MonoidalCategory R]
  (obj : List (SignedColor C) → R)
  (same : ∀ s t, (obj s ⟶ obj t) = RibbonGraphHom C s t)
  (append : ∀ s t, obj s ⊗ obj t = obj (s ++ t))
  (unit : 𝟙_ R = obj [])
  (left : ∀ x, HEq (λ_ (obj x)).hom (𝟙 (obj x)))
  (right : ∀ x, HEq (ρ_ (obj x)).hom (𝟙 (obj x)))
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

include unit left right

private theorem evalInGeom_empty_context {a b : List (SignedColor C)} (w : RibbonWord a b) :
    HEq (evalInGeom obj same append
      (((RibbonWord.id []).tensor w).tensor (.id []))) (evalInGeom obj same append w) := by
  let v := (RibbonWord.id []).tensor w
  have hr := evalInGeom_tensor_unit_right obj same append unit right v
  have hl := evalInGeom_tensor_unit_left obj same append unit left w
  exact (evalInGeom_castBoundary_heq obj same append _ _ _).symm.trans (heq_of_eq (hr.trans hl))

/-- The unit laws remove the two empty horizontal contexts and the final vertical slice. -/
theorem StandardProjection.SlicedProjection.evalInGeom_single (hg : D.IsGeneric) (F : LocalFeature G)
    (hctx : ∀ p : G.surface.CorePoint, (G.surface.location p).2 =
      (F.event.lower D + F.event.upper D) / 2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (ha : F.read.1 = s) (hb : F.read.2.1 = t)
    (onlyEvent : ∀ e : Event G, e.Occurs → e = F.event) :
    evalInGeom obj same append ((single hg (.ofFeature D F hctx)
      ((List.append_nil _).trans ha) ((List.append_nil _).trans hb) onlyEvent).readWord) =
      evalInGeom obj same append (F.read.2.2.castBoundary ha hb) := by
  let S := HorizontalSlice.ofFeature D F hctx
  change evalInGeom obj same append (((Slices.step S (.vertical S.top)).castBoundary _ _).readWord) = _
  erw [Slices.readWord_castBoundary ((List.append_nil _).trans ha) ((List.append_nil _).trans hb)
    (Slices.step S (.vertical S.top))]
  apply eq_of_heq
  refine (evalInGeom_castBoundary_heq obj same append _ _ _).trans ?_
  change HEq (evalInGeom obj same append (S.word.comp (.id S.top))) _
  rw [evalInGeom_comp, evalInGeom_id, Category.comp_id]
  exact (evalInGeom_empty_context obj same append unit left right F.read.2.2).trans
    (evalInGeom_castBoundary_heq obj same append ha hb _).symm

theorem StandardProjection.SlicedProjection.evalInGeom_ofSingleRead
    (hg : D.IsGeneric) (F : LocalFeature G)
    (hctx : ∀ p : G.surface.CorePoint, (G.surface.location p).2 =
      (F.event.lower D + F.event.upper D) / 2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (onlyEvent : ∀ e : Event G, e.Occurs → e = F.event)
    (w : RibbonWord s t) (he : F.read = ⟨s, t, w⟩) :
    evalInGeom obj same append (ofSingleRead hg F hctx onlyEvent w he).readWord =
      evalInGeom obj same append w := by
  have cast_read {r : (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b}
      (hr : r = ⟨s, t, w⟩) : r.2.2.castBoundary (congrArg Sigma.fst hr)
        (congrArg (fun x ↦ x.2.1) hr) = w := by subst r; rfl
  exact (evalInGeom_single obj same append unit left right hg F hctx _ _ onlyEvent).trans
    (congrArg (evalInGeom obj same append) (cast_read he))

/-- The evaluation of any slicing of the model crossing reads its signed crossing word. -/
theorem Crossing.evalInGeom_readWord (depth : ℝ) (hd : depth ≠ 0) (a b : SignedColor C)
    {P : StandardProjection (crossingTangle depth hd a b).val} (d : P.SlicedProjection) :
    evalInGeom obj same append d.readWord =
      evalInGeom obj same append (crossing (signOfDepth depth) a b) := by
  rw [d.readWord_eq (slicing depth hd a b)]
  exact SlicedProjection.evalInGeom_ofSingleRead obj same append unit left right _ _ _ _ _ _

/-- The geometric evaluation of any slicing of the elementary labeled coupon is its class. -/
theorem ElementaryCoupon.evalInGeom_readWord (f : boundaryObject s ⟶ boundaryObject t)
    {P : StandardProjection (coloredSurface s t f)} (d : P.SlicedProjection) :
    evalInGeom obj same append d.readWord = cast (same s t).symm d.realization := by
  rw [d.readWord_eq (slicing f)]
  have cast_coupon {a b : List (SignedColor C)} (ha : a = s) (hb : b = t) :
      (ofGenerator (.coupon (eqToHom (congrArg boundaryObject ha) ≫ f ≫
        eqToHom (congrArg boundaryObject hb.symm)))).castBoundary ha hb =
        ofGenerator (.coupon f) := by
    subst a b
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  exact (SlicedProjection.evalInGeom_single obj same append unit left right (projection_isGeneric f)
    (.coupon (0 : Fin 1)) (coupon_context f) (lowerColors s t 0) (upperColors s t 0)
    (event_eq_coupon f)).trans (congrArg (evalInGeom obj same append)
      (cast_coupon (lowerColors s t 0) (upperColors s t 0)))

end Turaev94.RibbonGraphs
