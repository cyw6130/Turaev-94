/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MarkedLetters

/-!
# The interpretation at fixed coupon ports

Every port on a coupon belongs to a band. Its directed mark, its object, and
the coupon label therefore have the same interpretation under every choice
of surgery-annulus reversal.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.AnnularInterpretation

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection SignedColor TauCeti
open scoped StrandMark

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []}

abbrev unchanged (G : ColoredRibbonSurface C [] []) := fun a => StrandDuality.keep (X := G.annulusColor a)

/-- Only fixed band marks occur at the two bases of a coupon. -/
def IsBandMark : SignedColor (StrandMark G.surface.Strand) → Prop
  | .up ⟨some (.inl _)⟩ | .down ⟨some (.inl _)⟩ => True
  | _ => False

variable (z : ∀ a, StrandDuality (G.annulusColor a))

private theorem signedColor_band (q : Fin G.surface.coupons) (e : Base) (i : Fin (G.surface.arity q e)) :
    IsBandMark (G.surface.signedColor (markedSurface G).bandColor (.coupon q e i)) := by
  cases e <;> simp only [RibbonSurface.signedColor] <;> split <;> trivial

theorem isBandMark_mem_couponBoundary (q : Fin G.surface.coupons) (e : Base) :
    ∀ k ∈ G.surface.couponBoundary (markedSurface G).bandColor q e, IsBandMark k := by
  intro k h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact signedColor_band q e i

theorem map_read_couponBoundary (q : Fin G.surface.coupons) (e : Base) :
    (G.surface.couponBoundary (markedSurface G).bandColor q e).map (read z) =
      G.surface.couponBoundary G.bandColor q e := by
  unfold RibbonSurface.couponBoundary
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  cases e <;> simp only [RibbonSurface.signedColor] <;> split <;> rfl

variable [BraidedCategory C] [BalancedCategory C]

/-- The cut isomorphism from the original reading to the changed reading. -/
noncomputable def strandIso (k : SignedColor (StrandMark G.surface.Strand)) :
    (read (unchanged G) k).object ≅ (read z k).object :=
  match k with
  | .down ⟨some (.inr a)⟩ => (z a).downIso
  | .up ⟨some (.inr a)⟩ => (z a).upIso
  | .down ⟨none⟩ | .up ⟨none⟩ | .down ⟨some (.inl _)⟩ | .up ⟨some (.inl _)⟩ => Iso.refl _

omit [BraidedCategory C] [BalancedCategory C] in
private theorem fixed_read (k : SignedColor (StrandMark G.surface.Strand)) (h : IsBandMark k) :
    read (unchanged G) k = read z k := by
  rcases k with ⟨⟨_ | (_ | _)⟩⟩ | ⟨⟨_ | (_ | _)⟩⟩ <;> first | rfl | contradiction

private theorem fixed_iso (k : SignedColor (StrandMark G.surface.Strand)) (h : IsBandMark k) :
    (strandIso z k).hom = eqToHom (congrArg SignedColor.object (fixed_read z k h)) := by
  rcases k with ⟨⟨_ | (_ | _)⟩⟩ | ⟨⟨_ | (_ | _)⟩⟩ <;> first | contradiction | rfl

theorem cutIso_band (s : List (SignedColor (StrandMark G.surface.Strand))) (h : ∀ k ∈ s, IsBandMark k)
    (eq : s.map (read (unchanged G)) = s.map (read z)) :
    (cutIso (strandIso z) s).hom = eqToHom (congrArg boundaryObject eq) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have head := fixed_read z a (h a List.mem_cons_self)
    have tail : s.map (read (unchanged G)) = s.map (read z) :=
      List.map_congr_left fun b hb ↦ fixed_read z b (h b (List.mem_cons_of_mem _ hb))
    change ((strandIso z a).hom ⊗ₘ (cutIso (strandIso z) s).hom) = _
    rw [fixed_iso z a (h a List.mem_cons_self), ih (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)) tail,
      tensorHom_def, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
    rfl

end Turaev94.KirbyCalculus.AnnularInterpretation
