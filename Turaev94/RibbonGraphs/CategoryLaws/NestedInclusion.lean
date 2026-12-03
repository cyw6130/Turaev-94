/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Lateral inclusions of nested juxtaposed surfaces

Shearing a placed piece adds the two displacement profiles. A map out of
a juxtaposition is determined by the two inclusions on its disjoint sets
of indexed pieces.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set

theorem lateralShift_add (a b : ℝ → ℝ) (p : Space) :
    lateralShift (a+b) p = lateralShift b (lateralShift a p) :=
  Prod.ext (add_assoc ..).symm rfl

private theorem map_shift_add (a b : ℝ → ℝ) (l : List (Set Space)) :
    l.map (lateralShift (a+b) '' ·) = (l.map (lateralShift a '' ·)).map (lateralShift b '' ·) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro S _
  rw [Function.comp_apply, image_image]
  exact image_congr fun p _ ↦ lateralShift_add a b p

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u v w y z : List (SignedColor C)}

theorem LateralInclusion.trans {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C t u}
    {L : ColoredRibbonSurface C v w} {a b : ℝ → ℝ} {iB iA iC jB jA jC}
    (A : LateralInclusion G H a iB iA iC) (B : LateralInclusion H L b jB jA jC) :
    LateralInclusion G L (a+b) (jB ∘ iB) (jA ∘ iA) (jC ∘ iC) where
  band i p hp := by rw [Function.comp_apply,B.band _ p hp,A.band _ p hp,lateralShift_add]
  start i := (B.start _).trans (A.start i)
  band_color i := (B.band_color _).trans (A.band_color i)
  annulus i p hp := by rw [Function.comp_apply,B.annulus _ p hp,A.annulus _ p hp,lateralShift_add]
  direction i := (B.direction _).trans (A.direction i)
  annulus_color i := (B.annulus_color _).trans (A.annulus_color i)
  coupon i p hp := by rw [Function.comp_apply,B.coupon _ p hp,A.coupon _ p hp,lateralShift_add]
  attachments i e := by rw [map_shift_add,A.attachments,B.attachments,Function.comp_apply]
  boundary i e := (A.boundary i e).trans (B.boundary _ e)
  color i := (A.color i).trans (B.color _)

/-- Assemble an inclusion out of a juxtaposition after its two shifts have been accounted for. -/
theorem Juxtaposition.lateralInclusion {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C t u}
    {L : ColoredRibbonSurface C (r++t) (s++u)} {N : ColoredRibbonSurface C y z}
    (P : Juxtaposition G H L) {d : ℝ → ℝ} {iB iA iC jB jA jC}
    (A : LateralInclusion G N (P.placement.leftShift+d) iB iA iC)
    (B : LateralInclusion H N (P.placement.rightShift+d) jB jA jC) :
    LateralInclusion L N d (Sum.elim iB jB ∘ P.bands.symm)
      (Sum.elim iA jA ∘ P.annuli.symm) (Sum.elim iC jC ∘ P.coupons.symm) := by
  constructor
  · intro b p hp
    obtain ⟨(i|i),rfl⟩ := P.bands.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.band i p hp).trans ((lateralShift_add ..).trans (congrArg (lateralShift d) (P.left.band i p hp).symm))
    · exact (B.band i p hp).trans ((lateralShift_add ..).trans (congrArg (lateralShift d) (P.right.band i p hp).symm))
  · intro b
    obtain ⟨(i|i),rfl⟩ := P.bands.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.start i).trans (P.left.start i).symm
    · exact (B.start i).trans (P.right.start i).symm
  · intro b
    obtain ⟨(i|i),rfl⟩ := P.bands.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.band_color i).trans (P.left.band_color i).symm
    · exact (B.band_color i).trans (P.right.band_color i).symm
  · intro b p hp
    obtain ⟨(i|i),rfl⟩ := P.annuli.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.annulus i p hp).trans ((lateralShift_add ..).trans (congrArg (lateralShift d) (P.left.annulus i p hp).symm))
    · exact (B.annulus i p hp).trans ((lateralShift_add ..).trans (congrArg (lateralShift d) (P.right.annulus i p hp).symm))
  · intro b
    obtain ⟨(i|i),rfl⟩ := P.annuli.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.direction i).trans (P.left.direction i).symm
    · exact (B.direction i).trans (P.right.direction i).symm
  · intro b
    obtain ⟨(i|i),rfl⟩ := P.annuli.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.annulus_color i).trans (P.left.annulus_color i).symm
    · exact (B.annulus_color i).trans (P.right.annulus_color i).symm
  · intro b p hp
    obtain ⟨(i|i),rfl⟩ := P.coupons.surjective b <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (A.coupon i p hp).trans ((lateralShift_add ..).trans (congrArg (lateralShift d) (P.left.coupon i p hp).symm))
    · exact (B.coupon i p hp).trans ((lateralShift_add ..).trans (congrArg (lateralShift d) (P.right.coupon i p hp).symm))
  · intro q e
    obtain ⟨(i|i),rfl⟩ := P.coupons.surjective q <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · rw [← A.attachments i e,map_shift_add,P.left.attachments]; rfl
    · rw [← B.attachments i e,map_shift_add,P.right.attachments]; rfl
  · intro q e
    obtain ⟨(i|i),rfl⟩ := P.coupons.surjective q <;> simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact (P.left.boundary i e).symm.trans (A.boundary i e)
    · exact (P.right.boundary i e).symm.trans (B.boundary i e)
  · intro q
    obtain ⟨(i|i),rfl⟩ := P.coupons.surjective q <;> dsimp only [Function.comp_apply] <;> rw [Equiv.symm_apply_apply]
    · exact (P.left.color i).symm.trans (A.color i)
    · exact (P.right.color i).symm.trans (B.color i)

end Turaev94.RibbonGraphs

