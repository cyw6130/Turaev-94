/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition

/-!
# Components of a stack of through bands

When every lower and upper band runs through the common boundary, a joined component
has precisely two pieces. Labelling both sets of bands by the same external slots gives
an explicit bijection with the open components and rules out new annuli.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

variable {k l m : ℕ} {G : RibbonSurface k l} {H : RibbonSurface l m}

/-- Labels identifying the upper partner of each lower band at a seam, with an unglued
base on every lower band. -/
structure ThroughBands (ι : Type*) (G : RibbonSurface k l) (H : RibbonSurface l m) where
  lower : ι ≃ Fin G.bands
  upper : ι ≃ Fin H.bands
  paired : ∀ i, meetsAtSeam G H (.inl (lower i)) (.inr (upper i))
  seam : ∀ i, lower.symm (G.ends.symm (.output i)).1 = upper.symm (H.ends.symm (.input i)).1
  free : ∀ i, ∃ e, ¬baseJoined G H (.inl (lower i)) e

namespace ThroughBands

variable {ι : Type*} (T : ThroughBands ι G H)

def label : StackBand G H → ι := Sum.elim T.lower.symm T.upper.symm

theorem label_eq {b c : StackBand G H} (h : Relation.EqvGen (meetsAtSeam G H) b c) :
    T.label b = T.label c := by
  induction h with
  | rel _ _ h => obtain ⟨i,rfl,rfl⟩ := h; exact T.seam i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

def componentEquiv : JoinedBand G H ≃ ι where
  toFun := Quotient.lift T.label (fun _ _ ↦ T.label_eq)
  invFun i := joinedComponent G H (.inl (T.lower i))
  left_inv A := by
    induction A using Quotient.inductionOn with | _ b =>
      cases b with
      | inl b => change joinedComponent G H (.inl (T.lower (T.lower.symm b))) = _; rw [Equiv.apply_symm_apply]; rfl
      | inr b =>
        change joinedComponent G H (.inl (T.lower (T.upper.symm b))) = joinedComponent G H (.inr b)
        simpa only [joinedComponent,Equiv.apply_symm_apply] using Quotient.sound (s := joinedBandSetoid G H) (.rel _ _ (T.paired (T.upper.symm b)))
  right_inv i := T.lower.symm_apply_apply i

include T in
theorem not_isClosed (A : JoinedBand G H) : ¬A.IsClosed G H := by
  obtain ⟨i,rfl⟩ := T.componentEquiv.symm.surjective A
  obtain ⟨e,he⟩ := T.free i
  exact fun h ↦ he (h (.inl (T.lower i)) rfl e)

def openComponentEquiv : ι ≃ {A : JoinedBand G H // ¬A.IsClosed G H} where
  toFun i := ⟨T.componentEquiv.symm i,T.not_isClosed _⟩
  invFun A := T.componentEquiv A.val
  left_inv := T.componentEquiv.apply_symm_apply
  right_inv _ := Subtype.ext (T.componentEquiv.symm_apply_apply _)

theorem upper_component (i : ι) :
    joinedComponent G H (.inr (T.upper i)) = T.componentEquiv.symm i :=
  (Quotient.sound (s := joinedBandSetoid G H) (.rel _ _ (T.paired i))).symm

/-- A union over all pieces of this component reduces to its two matched pieces. -/
theorem iUnion_component {α : Type*} (i : ι) (f : StackBand G H → Set α) :
    (⋃ b : {b : StackBand G H // joinedComponent G H b = T.componentEquiv.symm i}, f b.val) =
      f (.inl (T.lower i)) ∪ f (.inr (T.upper i)) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨⟨b,hb⟩,hx⟩ := mem_iUnion.mp hx
    have hi := congrArg T.componentEquiv hb
    rw [Equiv.apply_symm_apply] at hi
    rcases b with b|b
    · have h : T.lower.symm b = i := hi
      obtain rfl := h
      simpa using Or.inl (b := x ∈ f (.inr (T.upper (T.lower.symm b)))) hx
    · have h : T.upper.symm b = i := hi
      obtain rfl := h
      simpa using Or.inr (a := x ∈ f (.inl (T.lower (T.upper.symm b)))) hx
  · rintro (hx|hx)
    · exact mem_iUnion.mpr ⟨⟨_,rfl⟩,hx⟩
    · exact mem_iUnion.mpr ⟨⟨_,T.upper_component i⟩,hx⟩

end ThroughBands

end Turaev94.RibbonGraphs
