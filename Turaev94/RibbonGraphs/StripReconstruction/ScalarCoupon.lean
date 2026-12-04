/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeometricModels
public import Turaev94.RibbonGraphs.StripReconstruction.ClosedStrip
import Turaev94.RibbonGraphs.StripReconstruction.FrameMatching
import Turaev94.RibbonGraphs.Soundness.SingleEvent
import Turaev94.RibbonGraphs.RealizationProofs.Coupon
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Reconstruction of a closed strip containing one event

The complete slicing determines both the rectangular coupon and its scalar
label. Matching the actual frame to the model identifies the decorated
surfaces, including their oriented supports. The source and target lists
of the label are transported through the two empty port enumerations.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set CategoryTheory MonoidalCategory RibbonWord ElementaryCoupon

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}

private theorem interior {s t : List (SignedColor C)} {H : ColoredRibbonSurface C s t}
    (E : StandardProjection H) (r : Fin H.surface.coupons) :
    0 < (E.frame r).bottom ∧ (E.frame r).top < 1 := by
  let F := E.frame r
  have atBase (b : Base) : F.baseHeight b ∈ Ioo (0 : ℝ) 1 := by
    let p := (F.left, F.depth, F.baseHeight b)
    have mem : p ∈ (H.surface.coupon r).base b := ((E.flat r).2 b).superset
      ⟨⟨le_rfl,F.width_pos.le⟩,rfl,rfl⟩
    exact H.surface.coupon_interior r ((H.surface.coupon r).base_subset_support b mem)
  exact ⟨(atBase .bottom).1,(atBase .top).2⟩

private theorem cast_coupon {a b s t : List (SignedColor C)}
    (f : boundaryObject a ⟶ boundaryObject b) (ha : a = s) (hb : b = t) :
    (ofGenerator (.coupon f)).castBoundary ha hb = ofGenerator (.coupon
      (eqToHom (congrArg boundaryObject ha.symm) ≫ f ≫ eqToHom (congrArg boundaryObject hb))) := by
  subst s t
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Every closed one-event strip evaluates to its geometric class in the specified
graph category, for arbitrary frame, depth, smooth parametrization and label. -/
theorem realization_eq_evalInGeom_of_closed_single (M : RibbonGraphCategoryData C)
    (d : D.SlicedProjection) (h : d.slices.events.length = 1) :
    letI := M.category
    letI := M.monoidal
    cast (M.same [] []).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  obtain ⟨q, events, unique, arity, noBands, noAnnuli⟩ := d.exists_unique_coupon_of_closed_single h
  let := noBands
  let := noAnnuli
  have nil (b : Base) : G.surface.couponBoundary G.bandColor q b = [] := by
    apply List.length_eq_zero_iff.mp
    rw [RibbonSurface.couponBoundary, List.length_ofFn, arity]
  let f := eqToHom (congrArg boundaryObject (nil .bottom).symm) ≫ G.couponColor q ≫
    eqToHom (congrArg boundaryObject (nil .top))
  let H := coloredSurface [] [] f
  let P := projection f
  let j : Fin H.surface.coupons := (0 : Fin 1)
  obtain ⟨I, oriented, bases⟩ := CouponFrame.exists_isotopy_matching
    (interior D q) (interior P j) (D.flat q) (P.flat j) (D.coupon_blackboard q) (P.coupon_blackboard j)
  let indices : Fin G.surface.coupons ≃ Fin H.surface.coupons :=
    ⟨fun _ ↦ j, fun _ ↦ q, fun r ↦ (unique r).symm, fun r ↦ Subsingleton.elim (α := Fin 1) j r⟩
  have emptyImages (b : Base) : G.surface.attachmentImages q b = [] := by
    apply List.length_eq_zero_iff.mp
    rw [RibbonSurface.attachmentImages, List.length_ofFn, arity]
  have iso : AmbientIsotopic G H := by
    refine ⟨I, ⟨{
      bands := Equiv.equivOfIsEmpty _ (Fin 0)
      coupons := indices
      annuli := Equiv.equivOfIsEmpty _ (Fin 0)
      band_surface := isEmptyElim
      band_bases := isEmptyElim
      band_color := isEmptyElim
      annulus_surface := isEmptyElim
      annulus_direction := isEmptyElim
      annulus_color := isEmptyElim
      coupon_surface := fun r ↦ unique r ▸ oriented
      coupon_bases := fun r ↦ unique r ▸ bases
      coupon_attachments := ?_
      coupon_boundary := ?_
      coupon_color := ?_ }⟩⟩
    · intro r b
      change (G.surface.attachmentImages r b).map _ = H.surface.attachmentImages j b
      rw [unique r, emptyImages]
      cases b <;> rfl
    · intro r b
      change G.surface.couponBoundary G.bandColor r b = H.surface.couponBoundary H.bandColor j b
      rw [unique r,nil]
      cases b <;> rfl
    · intro r
      change HEq (G.couponColor r) (H.couponColor j)
      rw [unique r]
      have h₁ : HEq f (G.couponColor q) := (conj_eqToHom_iff_heq' _ _ _ _).mp rfl
      have h₂ : HEq (H.couponColor j) f := (conj_eqToHom_iff_heq' _ _ _ _).mp rfl
      exact h₁.symm.trans h₂.symm
  let F : LocalFeature G := .coupon q
  have onlyEvent (e : Event G) (he : e.Occurs) : e = F.event := by
    have mem := (d.complete e).mpr he
    rwa [events, List.mem_singleton] at mem
  have ctx (p : G.surface.CorePoint) (_ : (G.surface.location p).2 =
      (F.event.lower D + F.event.upper D)/2) :
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D) := by
    obtain ⟨b|a,_⟩ := p
    · exact isEmptyElim b
    · exact isEmptyElim a
  let std := single d.generic (.ofFeature D F ctx) ((List.append_nil _).trans (nil .bottom))
    ((List.append_nil _).trans (nil .top)) onlyEvent
  rw [d.readWord_eq std]
  have ev := evalInGeom_single (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append M.unit
    (fun s ↦ (M.unitors s).1) (fun s ↦ (M.unitors s).2) d.generic F ctx (nil .bottom) (nil .top) onlyEvent
  refine (congrArg (cast (M.same [] []).symm) iso.isotopyClass_eq).trans (Eq.trans ?_ ev.symm)
  change _ = evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append
    ((ofGenerator (.coupon (G.couponColor q))).castBoundary (nil .bottom) (nil .top))
  rw [cast_coupon]
  rfl

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
