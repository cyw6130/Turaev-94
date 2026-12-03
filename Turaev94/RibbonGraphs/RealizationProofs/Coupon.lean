/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Planar
public import Turaev94.RibbonGraphs.RealizationProofs.SingleSlice
public import Turaev94.RibbonGraphs.Category

/-!
# Realization of an elementary coupon

The straight band cores have strictly positive height derivative and miss the middle
level of the flat coupon. Its unique singular slice reads the given coupon morphism,
including when either boundary list is empty.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ElementaryCoupon

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (f : boundaryObject s ⟶ boundaryObject t)

theorem depth_zero (p : Space) (hp : p ∈ (coloredSurface s t f).surface.support) :
    p.2.1 = 0 := by
  obtain ⟨b, h⟩ | h := (mem_pieces_iff (strandStart ∘ labels s t) p).1 hp
  · exact ((boxes b).mem_support_iff p).1 h |>.2.1
  · exact ((couponBox s.length t.length).mem_support_iff p).1 h |>.2.1

private theorem core_eq (i : Fin (s.length + t.length)) (z : ℝ) :
    (coloredSurface s t f).surface.projectedCore (.inl i) z =
      let B := boxes (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length)
      (B.left + (B.right-B.left)*(1/2), B.bottom + (B.top-B.bottom)*z) := by
  change picture ((boxes _).point (1/2, z)) = _
  rw [FlatBox.point_apply]
  rfl

private theorem core_deriv (i : Fin (s.length + t.length)) (z : ℝ) :
    let B := boxes (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length)
    HasDerivAt ((coloredSurface s t f).surface.projectedCore (.inl i)) (0, B.top - B.bottom) z := by
  let B := boxes (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length)
  rw [funext (core_eq f i)]
  apply HasDerivAt.prodMk (hasDerivAt_const _ _)
  change HasDerivAt (fun x ↦ B.bottom + (B.top - B.bottom) * x) (B.top - B.bottom) z
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id z).const_mul (B.top - B.bottom)).const_add B.bottom)

theorem tangent_height_pos (p : (coloredSurface s t f).surface.CorePoint) :
    0 < ((coloredSurface s t f).surface.tangent p).2 := by
  obtain ⟨i | a, z⟩ := p
  · change 0 < (deriv ((coloredSurface s t f).surface.projectedCore (.inl i)) z.val).2
    rw [(core_deriv f i z).deriv]
    exact sub_pos.mpr (boxes _).height_pos
  · exact a.elim0

/-- The standard projection onto the plane containing the coupon and all its incident bands. -/
def projection : StandardProjection (coloredSurface s t f) :=
  .ofPlanar (depth_zero f) (fun _ ↦ (couponBox s.length t.length).frame)
    (fun _ ↦ FlatBox.frame_realizes _) (fun _ ↦ rfl)
    (fun _ _ h ↦ (h (Subsingleton.elim (α := Fin 1) _ _)).elim)
    (fun _ ↦ FlatBox.isBlackboard _) (fun a ↦ a.elim0) (fun _ ↦ FlatBox.isBlackboard _)
    (fun p he ↦ (tangent_height_pos f p).ne' (congrArg Prod.snd he))

private theorem height_deriv_ne (p : (coloredSurface s t f).surface.CorePoint) :
    deriv ((coloredSurface s t f).surface.heightFunction p.1) p.2.val ≠ 0 := by
  obtain ⟨i | a, z⟩ := p
  · let B := boxes (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length)
    change deriv (fun v ↦ ((coloredSurface s t f).surface.projectedCore (.inl i) v).2) _ ≠ 0
    rw [funext (core_eq f i)]
    have h := (((hasDerivAt_id z.val).const_mul (B.top-B.bottom)).const_add B.bottom).deriv
    simp only [id_eq, mul_one] at h
    change deriv (fun x ↦ B.bottom + (B.top-B.bottom)*x) z.val ≠ 0
    rw [h]
    exact (sub_pos.mpr B.height_pos).ne'
  · exact a.elim0

theorem event_eq_coupon (e : Event (coloredSurface s t f)) (h : e.Occurs) :
    e = .coupon (0 : Fin 1) := by
  cases e with
  | crossing p q =>
    have h₁ := depth_zero f _ ((coloredSurface s t f).surface.coreCurve_mem_support p)
    have h₂ := depth_zero f _ ((coloredSurface s t f).surface.coreCurve_mem_support q)
    exact (h.2.ne (h₁.trans h₂.symm)).elim
  | minimum p | maximum p => exact (height_deriv_ne f p h.2.deriv_eq_zero).elim
  | coupon q => exact congrArg Event.coupon (Subsingleton.elim (α := Fin 1) _ _)

theorem projection_isGeneric : (projection f).IsGeneric where
  finite := (Set.finite_singleton (.coupon (0 : Fin 1))).subset fun e h ↦ event_eq_coupon f e h
  isolated e e' h h' ne := (ne ((event_eq_coupon f e h).trans (event_eq_coupon f e' h').symm)).elim
  critical_extremum p h := ((tangent_height_pos f p).ne' h).elim
  min_nondegenerate p h := (height_deriv_ne f p h.2.deriv_eq_zero).elim
  max_nondegenerate p h := (height_deriv_ne f p h.2.deriv_eq_zero).elim

private theorem middle_empty (p : (coloredSurface s t f).surface.CorePoint) :
    ((coloredSurface s t f).surface.location p).2 ≠ (1/3 + 2/3) / 2 := by
  obtain ⟨i | a, z⟩ := p
  · change Fin (s.length + t.length) at i
    change ((coloredSurface s t f).surface.projectedCore (.inl i) z.val).2 ≠ _
    rw [core_eq f]
    have hz : z.val ∈ Icc (0 : ℝ) 1 := z.property
    cases (finSumFinEquiv.symm i : Fin s.length ⊕ Fin t.length) with
    | inl i => change (0 : ℝ) + (1/3 - 0) * z.val ≠ _; linarith [hz.2]
    | inr j => change (2/3 : ℝ) + (1 - 2/3) * z.val ≠ _; linarith [hz.1]
  · exact a.elim0

theorem coupon_context (p : (coloredSurface s t f).surface.CorePoint)
    (hp : ((coloredSurface s t f).surface.location p).2 =
      ((Event.coupon (0 : Fin 1)).lower (projection f) + (Event.coupon (0 : Fin 1)).upper (projection f)) / 2) :
    ((coloredSurface s t f).surface.location p).1 ∈
      Icc ((Event.coupon (0 : Fin 1)).left (projection f)) ((Event.coupon (0 : Fin 1)).right (projection f)) :=
  (middle_empty f p hp).elim

/-- The unique coupon event has empty neighboring contexts. -/
def slicing : SlicedProjection (projection f) :=
  .single (projection_isGeneric f)
    (.ofFeature _ (.coupon (0 : Fin 1)) (coupon_context f))
    ((List.append_nil _).trans (lowerColors s t 0)) ((List.append_nil _).trans (upperColors s t 0))
    (event_eq_coupon f)

private theorem cast_coupon {a b : List (SignedColor C)} (ha : a = s) (hb : b = t) :
    (RibbonWord.ofGenerator (.coupon (eqToHom (congrArg boundaryObject ha) ≫ f ≫
      eqToHom (congrArg boundaryObject hb.symm)))).castBoundary ha hb =
      .ofGenerator (.coupon f) := by
  subst a b
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

theorem slicing_readWord (mode : Bool) :
    WordEquiv mode (slicing f).readWord (.ofGenerator (.coupon f)) := by
  have h := SlicedProjection.single_readWord (mode := mode) (projection_isGeneric f)
    (.coupon (0 : Fin 1)) (coupon_context f) (lowerColors s t 0) (upperColors s t 0) (event_eq_coupon f)
  exact (cast_coupon f (lowerColors s t 0) (upperColors s t 0)) ▸ h

/-- An elementary coupon realizes its generator at the isotopy class of the flat rectangle. -/
theorem realizes_coupon :
    (RibbonWord.ofGenerator (.coupon f)).Realizes (coloredSurface s t f).isotopyClass :=
  ⟨_, projection f, slicing f, rfl, slicing_readWord f true⟩

end

end Turaev94.RibbonGraphs.ElementaryCoupon
