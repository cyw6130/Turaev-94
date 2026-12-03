/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.ClassTensor
import Turaev94.RibbonGraphs.CategoryLaws.NestedInclusion
import Turaev94.RibbonGraphs.CategoryLaws.TriplePlacement
import Turaev94.RibbonGraphs.CategoryLaws.TrackPlacement
import Turaev94.RibbonGraphs.CategoryLaws.ShearMatching

/-!
# Associativity of juxtaposition on isotopy classes

The three piece inclusions cover both parenthesizations in the same order.
Compatible placements make their endpoint charts differ by one common shear.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

private noncomputable def regroupPieces {α β γ δ ε X Y : Type*}
    (a : α ⊕ β ≃ δ) (b : β ⊕ γ ≃ ε) (x : δ ⊕ γ ≃ X) (y : α ⊕ ε ≃ Y) : X ≃ Y :=
  let e := x.symm.trans ((a.symm.sumCongr (Equiv.refl γ)).trans
    ((Equiv.sumAssoc α β γ).trans (((Equiv.refl α).sumCongr b).trans y)))
  Equiv.ofBijective
    (Sum.elim (Sum.elim (y ∘ Sum.inl) ((y ∘ Sum.inr) ∘ (b ∘ Sum.inl)) ∘ a.symm)
      ((y ∘ Sum.inr) ∘ (b ∘ Sum.inr)) ∘ x.symm) (by
        convert e.bijective using 1
        funext i
        obtain ⟨j|j,rfl⟩ := x.surjective i
        · obtain ⟨k|k,rfl⟩ := a.surjective j <;> simp [e,Function.comp_def]
        · simp [e,Function.comp_def])

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u v w : List (SignedColor C)}

private theorem regroup_surfaces (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t u)
    (K : ColoredRibbonSurface C v w) :
    HEq ((G.isotopyClass.juxtapose H.isotopyClass).juxtapose K.isotopyClass)
      (G.isotopyClass.juxtapose (H.isotopyClass.juxtapose K.isotopyClass)) := by
  obtain ⟨a,_,ha,_⟩ := exists_track_placement G.surface H.surface .refl .refl
  obtain ⟨b,hb,_⟩ := exists_track_placement H.surface K.surface .refl .refl
  let A := a.juxtaposition (G := G) (H := H)
  let B := b.juxtaposition (G := H) (H := K)
  obtain ⟨p,q,d,hd,d₀,d₁,i,j,k⟩ := exists_associative_placements A B ha hb
  let X := p.juxtaposition (G := a.coloredSurface (G := G) (H := H)) (H := K)
  let Y := q.juxtaposition (G := G) (H := b.coloredSurface (G := H) (H := K))
  have g := Y.left
  have h := B.left.trans Y.right
  have n := B.right.trans Y.right
  change _ = Y.placement.leftShift at i
  change _ = B.placement.leftShift + Y.placement.rightShift at j
  change _ = B.placement.rightShift + Y.placement.rightShift at k
  rw [← i] at g
  rw [← j] at h
  rw [← k] at n
  have inc := X.lateralInclusion (A.lateralInclusion g h) n
  have cmp := LateralInclusion.isotopyClass_heq (List.append_assoc r t v) (List.append_assoc s u w)
    (b := regroupPieces A.bands B.bands X.bands Y.bands)
    (n := regroupPieces A.annuli B.annuli X.annuli Y.annuli)
    (q := regroupPieces A.coupons B.coupons X.coupons Y.coupons) inc hd d₀ d₁
  rwa [(show IsJuxtaposition _ _ _ from ⟨X⟩).isotopyClass_eq_juxtapose,
    (show IsJuxtaposition _ _ _ from ⟨Y⟩).isotopyClass_eq_juxtapose,
    (show IsJuxtaposition _ _ _ from ⟨A⟩).isotopyClass_eq_juxtapose,
    (show IsJuxtaposition _ _ _ from ⟨B⟩).isotopyClass_eq_juxtapose] at cmp

/-- Rebracketing the concatenated boundary words preserves the horizontal tensor. -/
theorem RibbonGraphHom.juxtapose_assoc (g : RibbonGraphHom C r s) (h : RibbonGraphHom C t u)
    (k : RibbonGraphHom C v w) :
    HEq ((g.juxtapose h).juxtapose k) (g.juxtapose (h.juxtapose k)) := by
  induction g using Quotient.inductionOn with | _ G
  induction h using Quotient.inductionOn with | _ H
  induction k using Quotient.inductionOn with | _ K
  exact regroup_surfaces G H K

end Turaev94.RibbonGraphs

