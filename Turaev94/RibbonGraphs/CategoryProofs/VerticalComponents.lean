/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.JoinedBands
public import Turaev94.RibbonGraphs.Vertical

/-!
# Components of stacked vertical bands

Each boundary slot contributes exactly two band pieces and neither of the
two exterior bases is glued. This computes the indexing and the unions in
the decorated stack of two identity representatives.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

variable {n : ℕ} (dir : Fin n → Base)


/-- Identify a joined pair of vertical bands with its boundary slot. -/
noncomputable def verticalComponentEquiv : JoinedBand (verticalSurface dir) (verticalSurface dir) ≃ Fin n where
  toFun := Quotient.lift (Sum.elim id id) (fun _ _ h ↦ by
    induction h with
    | rel _ _ h => obtain ⟨i,rfl,rfl⟩ := h; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h j => exact h.trans j)
  invFun i := joinedComponent _ _ (.inl i)
  left_inv A := by
    induction A using Quotient.inductionOn with
    | _ b =>
      cases b with
      | inl i => rfl
      | inr i => exact joinedComponent_eq_at_seam (verticalSurface dir) (verticalSurface dir) i
  right_inv _ := rfl

theorem verticalComponentEquiv_left (i : Fin n) :
    verticalComponentEquiv dir (joinedComponent (verticalSurface dir) (verticalSurface dir) (.inl i)) = i := rfl

theorem verticalComponentEquiv_right (i : Fin n) :
    verticalComponentEquiv dir (joinedComponent (verticalSurface dir) (verticalSurface dir) (.inr i)) = i := rfl

theorem not_isClosed_verticalComponent (A : JoinedBand (verticalSurface dir) (verticalSurface dir)) :
    ¬ A.IsClosed (verticalSurface dir) (verticalSurface dir) := by
  obtain ⟨i, rfl⟩ := (verticalComponentEquiv dir).symm.surjective A
  intro h
  obtain ⟨j,hj⟩ := h (.inl i) rfl .bottom
  cases hj

/-- The open-component indexing used for the bands of the vertical identity. -/
noncomputable def verticalOpenComponentEquiv :
    {A : JoinedBand (verticalSurface dir) (verticalSurface dir) // ¬ A.IsClosed (verticalSurface dir) (verticalSurface dir)} ≃ Fin n :=
  (Equiv.subtypeUnivEquiv (not_isClosed_verticalComponent dir)).trans (verticalComponentEquiv dir)

/-- The two pieces belonging to one vertical component can be integrated into any union
by taking exactly the lower and upper contributions at its slot. -/
theorem iUnion_verticalComponent {α : Type*} (S : StackBand (verticalSurface dir) (verticalSurface dir) → Set α)
    (A : JoinedBand (verticalSurface dir) (verticalSurface dir)) :
    (⋃ b : {b : StackBand (verticalSurface dir) (verticalSurface dir) // joinedComponent (verticalSurface dir) (verticalSurface dir) b = A}, S b.val) =
      S (.inl (verticalComponentEquiv dir A)) ∪ S (.inr (verticalComponentEquiv dir A)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨(b|b),he⟩,hb⟩ := mem_iUnion.mp hx
    · have h := congrArg (verticalComponentEquiv dir) he
      exact Or.inl ((verticalComponentEquiv_left dir b ▸ h) ▸ hb)
    · have h := congrArg (verticalComponentEquiv dir) he
      exact Or.inr ((verticalComponentEquiv_right dir b ▸ h) ▸ hb)
  · rintro (hb|hb)
    · exact mem_iUnion.mpr ⟨⟨.inl _, (verticalComponentEquiv dir).injective rfl⟩,hb⟩
    · exact mem_iUnion.mpr ⟨⟨.inr _, (verticalComponentEquiv dir).injective rfl⟩,hb⟩

end Turaev94.RibbonGraphs
