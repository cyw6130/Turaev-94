/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.SeamWalk

/-!
# Ends of the directed paths in a stack

The seam relation has at most one successor and one predecessor. Two pieces
in the same component have a common forward continuation and a common
backward continuation. A finite open component consequently has a unique
initial base and a unique terminal base.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Function Relation
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

private theorem joinEquiv {α : Type*} (R : α → α → Prop)
    (u : ∀ {a b c}, R a b → R a c → b = c) : Equivalence (Join (ReflTransGen R)) :=
  equivalence_join_reflTransGen (fun _ b _ h k ↦ ⟨b,.refl, (u h k) ▸ .refl⟩)

private theorem component_join {R : StackBand G.surface H.surface → StackBand G.surface H.surface → Prop}
    (u : ∀ {a b c}, R a b → R a c → b = c)
    (crossing : ∀ {b c}, meetsAtSeam G.surface H.surface b c → R b c ∨ R c b)
    {b c} (h : joinedComponent G.surface H.surface b = joinedComponent G.surface H.surface c) :
    Join (ReflTransGen R) b c := by
  have equiv := joinEquiv R u
  have rel : EqvGen (meetsAtSeam G.surface H.surface) b c := Quotient.exact h
  clear h
  induction rel with
  | rel b c h =>
    obtain h|h := crossing h
    · exact ⟨c,.single h,.refl⟩
    · exact ⟨b,.refl,.single h⟩
  | refl b => exact equiv.refl b
  | symm _ _ _ ih => exact equiv.symm ih
  | trans _ _ _ _ _ ih hj => exact equiv.trans ih hj

theorem StackBand.common_successor {b c} (h : joinedComponent G.surface H.surface b =
    joinedComponent G.surface H.surface c) :
    ∃ d, ReflTransGen (Step G H) b d ∧ ReflTransGen (Step G H) c d :=
  component_join G H (R := Step G H) (Step.right_unique G H) (step_or_step_of_meetsAtSeam G H) h

theorem StackBand.common_predecessor {b c} (h : joinedComponent G.surface H.surface b =
    joinedComponent G.surface H.surface c) :
    ∃ d, ReflTransGen (Step G H) d b ∧ ReflTransGen (Step G H) d c := by
  obtain ⟨d,hd,hd'⟩ := component_join G H (R := swap (Step G H))
    (Step.left_unique G H) (fun h ↦ (step_or_step_of_meetsAtSeam G H h).symm) h
  exact ⟨d,reflTransGen_swap.mp hd,reflTransGen_swap.mp hd'⟩

namespace JoinedBand

/-- The band pieces in one joined component. -/
abbrev Pieces (A : JoinedBand G.surface H.surface) :=
  {b : StackBand G.surface H.surface // joinedComponent G.surface H.surface b = A}

private theorem finite_reverse {α : Type*} [Finite α] {R : α → α → Prop}
    (u : ∀ {a b c}, R a c → R b c → a = b) (h : ∀ a, ∃ b, R a b) : ∀ b, ∃ a, R a b := by
  choose f hf using h
  have hinj : Injective f := fun a b hab ↦ u (hab ▸ hf a) (hf b)
  intro b
  obtain ⟨a,rfl⟩ := Finite.surjective_of_injective hinj b
  exact ⟨a,hf a⟩

private theorem closed_of_directions (A : JoinedBand G.surface H.surface)
    (next : ∀ a : A.Pieces G H, ∃ b : A.Pieces G H, StackBand.Step G H a.val b.val)
    (prev : ∀ a : A.Pieces G H, ∃ b : A.Pieces G H, StackBand.Step G H b.val a.val) :
    A.IsClosed G.surface H.surface := by
  intro b hb e
  by_cases h : e = StackBand.start G H b
  · obtain ⟨c,hc⟩ := prev ⟨b,hb⟩
    exact h ▸ (StackBand.baseJoined_start_iff G H b).mpr ⟨c.val,hc⟩
  · obtain ⟨c,hc⟩ := next ⟨b,hb⟩
    exact ((Base.eq_opposite_iff_ne ..).mpr h) ▸ (StackBand.baseJoined_terminal_iff G H b).mpr ⟨c.val,hc⟩

/-- The unique free terminal base of an open component; all of its pieces lead to it. -/
theorem existsUnique_terminal (A : JoinedBand G.surface H.surface) (hA : ¬ A.IsClosed G.surface H.surface) :
    ∃! b : A.Pieces G H, ¬ baseJoined G.surface H.surface b.val (StackBand.start G H b.val).opposite := by
  classical
  have hex : ∃ b : A.Pieces G H, ¬ baseJoined G.surface H.surface b.val (StackBand.start G H b.val).opposite := by
    by_contra! hn
    apply hA
    have next (a : A.Pieces G H) : ∃ b : A.Pieces G H, StackBand.Step G H a.val b.val := by
      obtain ⟨b,h⟩ := (StackBand.baseJoined_terminal_iff G H _).mp (hn a)
      exact ⟨⟨b,(h.joinedComponent_eq G H).symm.trans a.property⟩,h⟩
    exact closed_of_directions G H A next (finite_reverse
      (fun h k ↦ Subtype.ext (StackBand.Step.left_unique G H h k)) next)
  obtain ⟨b,hb⟩ := hex
  refine ⟨b,hb,fun c hc ↦ ?_⟩
  obtain ⟨d,h,k⟩ := StackBand.common_successor G H (c.property.trans b.property.symm)
  rw [StackBand.baseJoined_terminal_iff] at hb hc
  exact Subtype.ext (((reflTransGen_iff_eq (fun _ h ↦ hc ⟨_,h⟩)).mp h).symm.trans
    ((reflTransGen_iff_eq (fun _ h ↦ hb ⟨_,h⟩)).mp k))

/-- The unique free starting base of an open component. -/
theorem existsUnique_initial (A : JoinedBand G.surface H.surface) (hA : ¬ A.IsClosed G.surface H.surface) :
    ∃! b : A.Pieces G H, ¬ baseJoined G.surface H.surface b.val (StackBand.start G H b.val) := by
  classical
  have hex : ∃ b : A.Pieces G H, ¬ baseJoined G.surface H.surface b.val (StackBand.start G H b.val) := by
    by_contra! hn
    apply hA
    have prev (a : A.Pieces G H) : ∃ b : A.Pieces G H, StackBand.Step G H b.val a.val := by
      obtain ⟨b,h⟩ := (StackBand.baseJoined_start_iff G H _).mp (hn a)
      exact ⟨⟨b,(h.joinedComponent_eq G H).trans a.property⟩,h⟩
    exact closed_of_directions G H A (finite_reverse
      (fun h k ↦ Subtype.ext (StackBand.Step.right_unique G H h k)) prev) prev
  obtain ⟨b,hb⟩ := hex
  refine ⟨b,hb,fun c hc ↦ ?_⟩
  obtain ⟨d,h,k⟩ := StackBand.common_predecessor G H (c.property.trans b.property.symm)
  rw [StackBand.baseJoined_start_iff] at hb hc
  exact Subtype.ext (((reflTransGen_iff_eq (r := swap (StackBand.Step G H)) (fun _ h ↦ hc ⟨_,h⟩)).mp
    (reflTransGen_swap.mpr h)).symm.trans ((reflTransGen_iff_eq (r := swap (StackBand.Step G H))
      (fun _ h ↦ hb ⟨_,h⟩)).mp (reflTransGen_swap.mpr k)))

end JoinedBand

end Turaev94.RibbonGraphs
