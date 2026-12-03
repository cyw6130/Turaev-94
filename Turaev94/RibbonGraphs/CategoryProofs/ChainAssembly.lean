/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainComponents
public import Turaev94.RibbonGraphs.CategoryProofs.ChainPorts
public import Turaev94.RibbonGraphs.CategoryProofs.StackColors
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Numbered geometric pieces of the vertical stack

Enumerate the open components by the band indices and the old annuli and
closed components by the annulus indices. The two coupon lists concatenate.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackAssembly

open Set CategoryTheory MonoidalCategory LateralPlacement
noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

abbrev AnnulusIndex := (Fin G.surface.annuli ⊕ Fin H.surface.annuli) ⊕ ClosedComponent G H

def bandEquiv := Finite.equivFin (OpenComponent G H)
def annulusEquiv := Finite.equivFin (AnnulusIndex G H)

def bandOf (A : OpenComponent G H) : Band := (JoinedBand.exists_presenting_band A).choose
theorem bandOf_spec (A : OpenComponent G H) : JoinedBand.PresentsBand A (bandOf G H A) :=
  (JoinedBand.exists_presenting_band A).choose_spec

def annulusOf : AnnulusIndex G H → Annulus
  | .inl (.inl a) => (G.surface.annulus a).compress 0
  | .inl (.inr a) => (H.surface.annulus a).compress (1/2)
  | .inr A => (JoinedBand.exists_presenting_annulus A).choose

theorem annulusOf_spec (A : ClosedComponent G H) : JoinedBand.PresentsAnnulus A (annulusOf G H (.inr A)) :=
  (JoinedBand.exists_presenting_annulus A).choose_spec

def pieces : RibbonPieces where
  bands := Nat.card (OpenComponent G H)
  annuli := Nat.card (AnnulusIndex G H)
  coupons := G.surface.coupons + H.surface.coupons
  band i := bandOf G H ((bandEquiv G H).symm i)
  annulus i := annulusOf G H ((annulusEquiv G H).symm i)
  coupon := Fin.addCases (fun q ↦ (G.surface.coupon q).compress 0) (fun q ↦ (H.surface.coupon q).compress (1/2))

@[simp] theorem band_apply (A : OpenComponent G H) :
    (pieces G H).band (bandEquiv G H A) = bandOf G H A := by simp [pieces]

@[simp] theorem annulus_apply (a : AnnulusIndex G H) :
    (pieces G H).annulus (annulusEquiv G H a) = annulusOf G H a := by simp [pieces]

@[simp] theorem lower_coupon_apply (q : Fin G.surface.coupons) :
    (pieces G H).coupon (q.castAdd H.surface.coupons) = (G.surface.coupon q).compress 0 := by simp [pieces]

@[simp] theorem upper_coupon_apply (q : Fin H.surface.coupons) :
    (pieces G H).coupon (Fin.natAdd G.surface.coupons q) = (H.surface.coupon q).compress (1/2) := by simp [pieces]

theorem pieces_support : (pieces G H).support = stackedSupport G.surface H.surface := by
  classical
  rw [stackedSupport_eq_union_joinedBands,RibbonPieces.support]
  erw [← (bandEquiv G H).surjective.iUnion_comp (fun i ↦ ((pieces G H).band i).support),
    ← (annulusEquiv G H).surjective.iUnion_comp (fun i ↦ ((pieces G H).annulus i).support)]
  conv_lhs => simp only [band_apply,annulus_apply,Set.iUnion_sum]
  have eq : (⋃ A : JoinedBand G.surface H.surface, A.support G.surface H.surface) =
      (⋃ A : OpenComponent G H, A.val.support G.surface H.surface) ∪
      ⋃ A : ClosedComponent G H, A.val.support G.surface H.surface := by
    ext x; simp only [mem_union,mem_iUnion]
    constructor
    · rintro ⟨a,h⟩
      by_cases hc : a.IsClosed G.surface H.surface
      · exact Or.inr ⟨⟨a,hc⟩,h⟩
      · exact Or.inl ⟨⟨a,hc⟩,h⟩
    · rintro (⟨a,h⟩|⟨a,h⟩) <;> exact ⟨a.val,h⟩
  have coupons : (⋃ q, ((pieces G H).coupon q).support) =
      (⋃ q, compressHeight 0 '' (G.surface.coupon q).support) ∪
      ⋃ q, compressHeight (1/2) '' (H.surface.coupon q).support := by
    rw [← union_fin_append]
    apply iUnion_congr
    intro q
    induction q using Fin.addCases <;> simp [Coupon.compress,Rectangle.compress]
  rw [eq,coupons]
  simp only [(bandOf_spec ..).support,(annulusOf_spec ..).support]
  simp only [annulusOf,Annulus.compress,SmoothPatch.compress_support]
  ac_rfl

def componentEnds : OpenComponent G H × Base ≃ StackPorts.Target G.surface H.surface :=
  (survivingEndEquiv G H).trans (StackPorts.equiv G.surface H.surface).symm

def ends : Fin (pieces G H).bands × Base ≃ StackPorts.Target G.surface H.surface :=
  ((bandEquiv G H).symm.prodCongr (Equiv.refl Base)).trans (componentEnds G H)

/-- The two original coordinates of the end recovered from a port. -/
theorem end_source (A : OpenComponent G H) (a : Base) :
    StackPorts.oldEnd G.surface H.surface (componentEnds G H (A,a)) =
      let b := (JoinedBand.endPiece G H A a).val
      (b,b.originalBase G H a) := by
  exact congrArg Subtype.val ((StackPorts.equiv G.surface H.surface).apply_symm_apply _)

theorem ends_apply (A : OpenComponent G H) (a : Base) :
    ends G H (bandEquiv G H A,a) = componentEnds G H (A,a) := by
  change componentEnds G H ((bandEquiv G H).symm (bandEquiv G H A),a) = _
  rw [Equiv.symm_apply_apply]

theorem ends_symm_apply (p : StackPorts.Target G.surface H.surface) :
    (ends G H).symm p =
      (bandEquiv G H ((componentEnds G H).symm p).1,((componentEnds G H).symm p).2) := rfl

/-- Original half, band, and base carrying a new port. -/
theorem source_of_port (p : StackPorts.Target G.surface H.surface) :
    let A := ((componentEnds G H).symm p).1
    let a := ((componentEnds G H).symm p).2
    let b := (JoinedBand.endPiece G H A a).val
    (b,b.originalBase G H a) = StackPorts.oldEnd G.surface H.surface p := by
  simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using
    (end_source G H ((componentEnds G H).symm p).1 ((componentEnds G H).symm p).2).symm

end

end Turaev94.RibbonGraphs.StackAssembly
