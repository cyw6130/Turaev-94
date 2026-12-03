/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainBases

/-!
# Separation of the embedded pieces in the stack

Old annuli and coupons lie strictly inside their original half-slab. Within
a half-slab compression is injective. Distinct joined components are disjoint
by the uniqueness of the band covering a boundary interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackAssembly

open Set CategoryTheory MonoidalCategory LateralPlacement
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

theorem disjoint_halves {A B : Set Space} (lo : ∀ x ∈ A, x.2.2 ≤ 1) (hi : ∀ x ∈ B, 0 ≤ x.2.2)
      (strict : (∀ x ∈ A, x.2.2 < 1) ∨ ∀ x ∈ B, 0 < x.2.2) :
    Disjoint (compressHeight 0 '' A) (compressHeight (1/2) '' B) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have eq := congrArg (fun x : Space ↦ x.2.2) he
  change 1/2+q.2.2/2 = 0+p.2.2/2 at eq
  obtain h|h := strict
  · linarith [h p hp,hi q hq]
  · linarith [h q hq,lo p hp]

abbrev OldAnnuli := Fin G.surface.annuli ⊕ Fin H.surface.annuli

noncomputable def oldAnnulusSupport (a : OldAnnuli G H) : Set Space := (annulusOf G H (.inl a)).support

theorem disjoint_oldAnnuli {a b : OldAnnuli G H} (hab : a ≠ b) :
    Disjoint (oldAnnulusSupport G H a) (oldAnnulusSupport G H b) := by
  cases a <;> cases b
  all_goals simp only [oldAnnulusSupport,annulusOf,Annulus.compress,SmoothPatch.compress_support]
  case inl.inl a b =>
    exact disjoint_image_of_injective (compressHeight_injective _)
      (G.surface.disjoint_annuli (fun he ↦ hab (congrArg Sum.inl he)))
  case inr.inr a b =>
    exact disjoint_image_of_injective (compressHeight_injective _)
      (H.surface.disjoint_annuli (fun he ↦ hab (congrArg Sum.inr he)))
  case inl.inr a b =>
    exact disjoint_halves (fun _ h ↦ (G.surface.annulus_interior a h).2.le)
      (fun _ h ↦ (H.surface.annulus_interior b h).1.le) (.inl fun _ h ↦ (G.surface.annulus_interior a h).2)
  case inr.inl b a =>
    exact Disjoint.symm (disjoint_halves (fun _ h ↦ (G.surface.annulus_interior a h).2.le)
      (fun _ h ↦ (H.surface.annulus_interior b h).1.le) (.inl fun _ h ↦ (G.surface.annulus_interior a h).2))

theorem joined_oldAnnulus (A : JoinedBand G.surface H.surface) (a : OldAnnuli G H) :
    Disjoint (A.support G.surface H.surface) (oldAnnulusSupport G H a) := by
  apply Set.disjoint_iUnion_left.mpr
  rintro ⟨b,hb⟩
  change Disjoint (compressedBand G.surface H.surface b) (oldAnnulusSupport G H a)
  clear hb
  cases b <;> cases a
  all_goals simp only [oldAnnulusSupport,annulusOf,Annulus.compress,SmoothPatch.compress_support,compressedBand]
  case inl.inl b a =>
    exact disjoint_image_of_injective (compressHeight_injective _) (G.surface.band_annulus b a)
  case inr.inr b a =>
    exact disjoint_image_of_injective (compressHeight_injective _) (H.surface.band_annulus b a)
  case inl.inr b a =>
    exact disjoint_halves (fun _ h ↦ (G.surface.in_slab _ (G.surface.band_subset b h)).2)
      (fun _ h ↦ (H.surface.annulus_interior a h).1.le) (.inr fun _ h ↦ (H.surface.annulus_interior a h).1)
  case inr.inl b a =>
    exact Disjoint.symm (disjoint_halves (fun _ h ↦ (G.surface.annulus_interior a h).2.le)
      (fun _ h ↦ (H.surface.in_slab _ (H.surface.band_subset b h)).1) (.inl fun _ h ↦ (G.surface.annulus_interior a h).2))

theorem distinct_bands : Pairwise fun i j ↦ Disjoint ((pieces G H).band i).support ((pieces G H).band j).support := by
  intro i j h
  obtain ⟨A,rfl⟩ := (bandEquiv G H).surjective i
  obtain ⟨B,rfl⟩ := (bandEquiv G H).surjective j
  rw [band_apply,band_apply,(bandOf_spec ..).support,(bandOf_spec ..).support]
  exact JoinedBand.disjoint_support _ _ (fun he ↦ h (congrArg _ (Subtype.ext he)))

theorem distinct_annuli : Pairwise fun i j ↦ Disjoint ((pieces G H).annulus i).support ((pieces G H).annulus j).support := by
  intro i j h
  obtain ⟨a,rfl⟩ := (annulusEquiv G H).surjective i
  obtain ⟨b,rfl⟩ := (annulusEquiv G H).surjective j
  rw [annulus_apply,annulus_apply]
  cases a <;> cases b
  case inl.inl a b =>
    exact disjoint_oldAnnuli G H (fun he ↦ h (congrArg _ (congrArg Sum.inl he)))
  case inl.inr a B => rw [(annulusOf_spec ..).support]; exact (joined_oldAnnulus G H B.val a).symm
  case inr.inl A b => rw [(annulusOf_spec ..).support]; exact joined_oldAnnulus G H A.val b
  case inr.inr A B =>
    rw [(annulusOf_spec ..).support,(annulusOf_spec ..).support]
    exact JoinedBand.disjoint_support _ _ (fun he ↦ h (congrArg _ (congrArg Sum.inr (Subtype.ext he))))

theorem band_annulus (i : Fin (pieces G H).bands) (j : Fin (pieces G H).annuli) :
    Disjoint ((pieces G H).band i).support ((pieces G H).annulus j).support := by
  obtain ⟨A,rfl⟩ := (bandEquiv G H).surjective i
  obtain ⟨j,rfl⟩ := (annulusEquiv G H).surjective j
  rw [band_apply,annulus_apply,(bandOf_spec ..).support]
  obtain a|B := j
  · exact joined_oldAnnulus G H A.val a
  · rw [(annulusOf_spec ..).support]
    exact JoinedBand.disjoint_support _ _ (fun he ↦ A.property (he ▸ B.property))

theorem distinct_coupons : Pairwise fun i j ↦ Disjoint ((pieces G H).coupon i).support ((pieces G H).coupon j).support := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [lower_coupon_apply,upper_coupon_apply,Coupon.compress,Rectangle.compress,SmoothPatch.compress_support]
  case left.left a b =>
    exact disjoint_image_of_injective (compressHeight_injective _)
      (G.surface.disjoint_coupons (fun he ↦ h (congrArg _ he)))
  case right.right a b =>
    exact disjoint_image_of_injective (compressHeight_injective _)
      (H.surface.disjoint_coupons (fun he ↦ h (congrArg _ he)))
  case left.right a b =>
    exact disjoint_halves (fun _ h ↦ (G.surface.coupon_interior a h).2.le)
      (fun _ h ↦ (H.surface.coupon_interior b h).1.le) (.inl fun _ h ↦ (G.surface.coupon_interior a h).2)
  case right.left b a =>
    exact Disjoint.symm (disjoint_halves (fun _ h ↦ (G.surface.coupon_interior a h).2.le)
      (fun _ h ↦ (H.surface.coupon_interior b h).1.le) (.inl fun _ h ↦ (G.surface.coupon_interior a h).2))

theorem coupon_oldAnnulus (q : Fin (pieces G H).coupons) (a : OldAnnuli G H) :
    Disjoint ((pieces G H).coupon q).support (oldAnnulusSupport G H a) := by
  induction q using Fin.addCases <;> cases a
  all_goals simp only [lower_coupon_apply,upper_coupon_apply,Coupon.compress,Rectangle.compress,
    oldAnnulusSupport,annulusOf,Annulus.compress,SmoothPatch.compress_support]
  case left.inl q a =>
    exact disjoint_image_of_injective (compressHeight_injective _) (G.surface.coupon_annulus q a)
  case right.inr q a =>
    exact disjoint_image_of_injective (compressHeight_injective _) (H.surface.coupon_annulus q a)
  case left.inr q a =>
    exact disjoint_halves (fun _ h ↦ (G.surface.coupon_interior q h).2.le)
      (fun _ h ↦ (H.surface.annulus_interior a h).1.le) (.inl fun _ h ↦ (G.surface.coupon_interior q h).2)
  case right.inl q a =>
    exact Disjoint.symm (disjoint_halves (fun _ h ↦ (G.surface.annulus_interior a h).2.le)
      (fun _ h ↦ (H.surface.coupon_interior q h).1.le) (.inl fun _ h ↦ (G.surface.annulus_interior a h).2))

end Turaev94.RibbonGraphs.StackAssembly
