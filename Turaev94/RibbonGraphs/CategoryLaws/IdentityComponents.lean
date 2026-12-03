/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.JoinedBands
public import Turaev94.RibbonGraphs.Vertical

/-!
# Band components after inserting vertical identity bands

A vertical band is attached at just one of its two bases. Removing it from
its joined component leaves exactly one band of the original surface, even
when both ends of that band lie on the gluing plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

namespace RibbonSurface

variable (G : RibbonSurface k l)

/-- Collapse the lower identity bands onto the bands at the corresponding input slots. -/
noncomputable def lowerIdentityComponentEquiv (d : Fin k → Base) :
    JoinedBand (verticalSurface d) G ≃ Fin G.bands where
  toFun := Quotient.lift (Sum.elim (fun i ↦ (G.ends.symm (.input i)).1) id) (fun _ _ h ↦ by
    induction h with
    | rel _ _ h => obtain ⟨i,rfl,rfl⟩ := h; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh)
  invFun b := joinedComponent _ _ (.inr b)
  left_inv A := by
    induction A using Quotient.inductionOn with
    | _ b =>
      cases b with
      | inl i => exact (joinedComponent_eq_at_seam (verticalSurface d) G i).symm
      | inr b => rfl
  right_inv _ := rfl

/-- Collapse the upper identity bands onto the bands at the corresponding output slots. -/
noncomputable def upperIdentityComponentEquiv (d : Fin l → Base) :
    JoinedBand G (verticalSurface d) ≃ Fin G.bands where
  toFun := Quotient.lift (Sum.elim id (fun i ↦ (G.ends.symm (.output i)).1)) (fun _ _ h ↦ by
    induction h with
    | rel _ _ h => obtain ⟨i,rfl,rfl⟩ := h; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh)
  invFun b := joinedComponent _ _ (.inl b)
  left_inv A := by
    induction A using Quotient.inductionOn with
    | _ b =>
      cases b with
      | inl b => rfl
      | inr i => exact joinedComponent_eq_at_seam G (verticalSurface d) i
  right_inv _ := rfl

theorem not_isClosed_lower_identity (d : Fin k → Base) (A : JoinedBand (verticalSurface d) G) :
    ¬ A.IsClosed (verticalSurface d) G := by
  obtain ⟨b,rfl⟩ := (G.lowerIdentityComponentEquiv d).symm.surjective A
  intro h
  obtain ⟨i,hi⟩ := h (.inr b) rfl .bottom
  have he : G.ends.symm (.input i) = (b,.bottom) := G.ends.symm_apply_eq.mpr hi.symm
  have same := joinedComponent_eq_at_seam (verticalSurface d) G i
  rw [he] at same
  obtain ⟨_,impossible⟩ := h (.inl i) same .bottom
  cases impossible

theorem not_isClosed_upper_identity (d : Fin l → Base) (A : JoinedBand G (verticalSurface d)) :
    ¬ A.IsClosed G (verticalSurface d) := by
  obtain ⟨b,rfl⟩ := (G.upperIdentityComponentEquiv d).symm.surjective A
  intro h
  obtain ⟨i,hi⟩ := h (.inl b) rfl .bottom
  have he : G.ends.symm (.output i) = (b,.bottom) := G.ends.symm_apply_eq.mpr hi.symm
  have same := joinedComponent_eq_at_seam G (verticalSurface d) i
  rw [he] at same
  obtain ⟨_,impossible⟩ := h (.inr i) same.symm .top
  cases impossible

/-- A point of a component belongs to its original band or to an incident lower identity band. -/
theorem mem_iUnion_lower_identity {α : Type*} (d : Fin k → Base)
    (S : StackBand (verticalSurface d) G → Set α) (b : Fin G.bands) (p : α) :
    (p ∈ ⋃ i : {i // joinedComponent (verticalSurface d) G i = joinedComponent _ _ (.inr b)},
      S i.val) ↔ p ∈ S (.inr b) ∨ ∃ i : Fin k, (G.ends.symm (.input i)).1 = b ∧ p ∈ S (.inl i) := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨i|j,h⟩,hp⟩
    · exact Or.inr ⟨i, congrArg (G.lowerIdentityComponentEquiv d) h,hp⟩
    · have hj : j = b := congrArg (G.lowerIdentityComponentEquiv d) h
      exact Or.inl (hj ▸ hp)
  · rintro (hp|⟨i,hi,hp⟩)
    · exact ⟨⟨.inr b,rfl⟩,hp⟩
    · exact ⟨⟨.inl i, (G.lowerIdentityComponentEquiv d).injective hi⟩,hp⟩

/-- A point of a component belongs to its original band or to an incident upper identity band. -/
theorem mem_iUnion_upper_identity {α : Type*} (d : Fin l → Base)
    (S : StackBand G (verticalSurface d) → Set α) (b : Fin G.bands) (p : α) :
    (p ∈ ⋃ i : {i // joinedComponent G (verticalSurface d) i = joinedComponent _ _ (.inl b)},
      S i.val) ↔ p ∈ S (.inl b) ∨ ∃ i : Fin l, (G.ends.symm (.output i)).1 = b ∧ p ∈ S (.inr i) := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨j|i,h⟩,hp⟩
    · have hj : j = b := congrArg (G.upperIdentityComponentEquiv d) h
      exact Or.inl (hj ▸ hp)
    · exact Or.inr ⟨i, congrArg (G.upperIdentityComponentEquiv d) h,hp⟩
  · rintro (hp|⟨i,hi,hp⟩)
    · exact ⟨⟨.inl b,rfl⟩,hp⟩
    · exact ⟨⟨.inr i, (G.upperIdentityComponentEquiv d).injective hi⟩,hp⟩

end RibbonSurface

end Turaev94.RibbonGraphs

