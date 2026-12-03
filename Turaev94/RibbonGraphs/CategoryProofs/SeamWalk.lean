/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
import Turaev94.RibbonGraphs.Elementary

/-!
# Following the core across a stacking seam

At each common slot exactly one incident band points into the seam. Following
that end to the starting base of the other band gives a partial bijection.
Its undirected connected components are precisely the joined bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Function Relation
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}

/-- The other base of a parametrized band. -/
def Base.opposite : Base → Base
  | .bottom => .top
  | .top => .bottom

theorem Base.eq_opposite_iff_ne (a b : Base) : a = b.opposite ↔ a ≠ b := by
  cases a <;> cases b <;> decide

namespace StackBand

variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- The starting base of a band piece before joining. -/
def start : StackBand G.surface H.surface → Base
  | .inl b => (G.surface.band b).start
  | .inr b => (H.surface.band b).start

/-- The lower band base at the common slot. -/
def lowerEnd (i : Fin s.length) : StackBand G.surface H.surface × Base :=
  let b := G.surface.ends.symm (.output i)
  (.inl b.1,b.2)

/-- The upper band base at the common slot. -/
def upperEnd (i : Fin s.length) : StackBand G.surface H.surface × Base :=
  let b := H.surface.ends.symm (.input i)
  (.inr b.1,b.2)

private theorem lower_inj : Injective (lowerEnd G H) := by
  intro i j h
  have h' : G.surface.ends.symm (.output i) = G.surface.ends.symm (.output j) :=
    Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (congrArg (Prod.snd : StackBand G.surface H.surface × Base → Base) h)
  exact Port.output.inj (G.surface.ends.symm.injective h')

private theorem upper_inj : Injective (upperEnd G H) := by
  intro i j h
  have h' : H.surface.ends.symm (.input i) = H.surface.ends.symm (.input j) :=
    Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (congrArg (Prod.snd : StackBand G.surface H.surface × Base → Base) h)
  exact Port.input.inj (H.surface.ends.symm.injective h')

private theorem different (i j : Fin s.length) : lowerEnd G H i ≠ upperEnd G H j :=
  fun h ↦ Sum.inl_ne_inr (congrArg (Prod.fst : StackBand G.surface H.surface × Base → _) h)

/-- The two band bases at a common slot, in either order. -/
def SeamPair (p q : StackBand G.surface H.surface × Base) : Prop :=
  ∃ i, (p = lowerEnd G H i ∧ q = upperEnd G H i) ∨ (p = upperEnd G H i ∧ q = lowerEnd G H i)

private theorem paired_symm {p q} : SeamPair G H p q → SeamPair G H q p := by
  rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨i,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩

private theorem paired_unique {p q q'} (h : SeamPair G H p q) (h' : SeamPair G H p q') : q = q' := by
  obtain ⟨i, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · obtain ⟨j,⟨a,rfl⟩|⟨a,rfl⟩⟩ := h'
    · rw [lower_inj G H a]
    · exact (different G H i j a).elim
  · obtain ⟨j,⟨a,rfl⟩|⟨a,rfl⟩⟩ := h'
    · exact (different G H j i a.symm).elim
    · rw [upper_inj G H a]

/-- Crossing from the terminal base of one directed core to the initial base of its successor. -/
def Step (b c : StackBand G.surface H.surface) : Prop :=
  SeamPair G H (b,(start G H b).opposite) (c,start G H c)

theorem Step.right_unique {b c d} (h : Step G H b c) (h' : Step G H b d) : c = d :=
  congrArg Prod.fst (paired_unique G H h h')

theorem Step.left_unique {b c d} (h : Step G H b d) (h' : Step G H c d) : b = c :=
  congrArg Prod.fst (paired_unique G H (paired_symm G H h) (paired_symm G H h'))

private theorem seam_starts (i : Fin s.length) :
    start G H (lowerEnd G H i).1 = (lowerEnd G H i).2 ↔
      start G H (upperEnd G H i).1 ≠ (upperEnd G H i).2 := by
  have h := (G.output_colors i).trans (H.input_colors i).symm
  simp only [RibbonSurface.signedColor] at h
  change (G.surface.band _).start = _ ↔ (H.surface.band _).start ≠ _
  split at h <;> split at h <;> simp_all [lowerEnd,upperEnd]

theorem step_or_step_of_meetsAtSeam {b c} (h : meetsAtSeam G.surface H.surface b c) :
    Step G H b c ∨ Step G H c b := by
  obtain ⟨i,rfl,rfl⟩ := h
  let a := lowerEnd G H i
  let b := upperEnd G H i
  change Step G H a.1 b.1 ∨ Step G H b.1 a.1
  by_cases h : start G H a.1 = a.2
  · have hb : b.2 = (start G H b.1).opposite := (Base.eq_opposite_iff_ne ..).mpr
      (Ne.symm ((seam_starts G H i).mp h))
    exact Or.inr ⟨i,Or.inr ⟨Prod.ext rfl hb.symm,Prod.ext rfl h⟩⟩
  · have hb : start G H b.1 = b.2 := Classical.not_not.mp (h ∘ (seam_starts G H i).mpr)
    have ha := (Base.eq_opposite_iff_ne ..).mpr (Ne.symm h)
    exact Or.inl ⟨i,Or.inl ⟨Prod.ext rfl ha.symm,Prod.ext rfl hb⟩⟩

theorem Step.joinedComponent_eq {b c} (h : Step G H b c) :
    joinedComponent G.surface H.surface b = joinedComponent G.surface H.surface c := by
  obtain ⟨i,⟨ha,hb⟩|⟨ha,hb⟩⟩ := h
  · exact (congrArg (joinedComponent G.surface H.surface) (congrArg Prod.fst ha)).trans
      ((joinedComponent_eq_at_seam _ _ i).trans
        (congrArg (joinedComponent G.surface H.surface) (congrArg Prod.fst hb).symm))
  · exact (congrArg (joinedComponent G.surface H.surface) (congrArg Prod.fst ha)).trans
      ((joinedComponent_eq_at_seam _ _ i).symm.trans
        (congrArg (joinedComponent G.surface H.surface) (congrArg Prod.fst hb).symm))

private theorem paired_starts {p q} (h : SeamPair G H p q) :
    start G H p.1 = p.2 ↔ start G H q.1 ≠ q.2 := by
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact seam_starts G H i
  · have h := seam_starts G H i
    tauto

private theorem joined_iff_paired (b : StackBand G.surface H.surface) (e : Base) :
    baseJoined G.surface H.surface b e ↔ ∃ q, SeamPair G H (b,e) q := by
  constructor
  · cases b with
    | inl b =>
      rintro ⟨i,hi⟩
      have he := G.surface.ends.eq_symm_apply.mpr hi
      exact ⟨upperEnd G H i,i,Or.inl ⟨Prod.ext (congrArg Sum.inl (congrArg Prod.fst he))
        (congrArg (Prod.snd : Fin G.surface.bands × Base → Base) he),rfl⟩⟩
    | inr b =>
      rintro ⟨i,hi⟩
      have he := H.surface.ends.eq_symm_apply.mpr hi
      exact ⟨lowerEnd G H i,i,Or.inr ⟨Prod.ext (congrArg Sum.inr (congrArg Prod.fst he))
        (congrArg (Prod.snd : Fin H.surface.bands × Base → Base) he),rfl⟩⟩
  · rintro ⟨q,i,⟨h,_⟩|⟨h,_⟩⟩
    · rw [show b = _ from congrArg Prod.fst h,show e = _ from congrArg Prod.snd h]
      exact ⟨i,G.surface.ends.apply_symm_apply _⟩
    · rw [show b = _ from congrArg Prod.fst h,show e = _ from congrArg Prod.snd h]
      exact ⟨i,H.surface.ends.apply_symm_apply _⟩

theorem baseJoined_terminal_iff (b : StackBand G.surface H.surface) :
    baseJoined G.surface H.surface b (start G H b).opposite ↔ ∃ c, Step G H b c := by
  rw [joined_iff_paired]
  constructor
  · rintro ⟨⟨c,e⟩,h⟩
    have hn : start G H b ≠ (start G H b).opposite := by cases start G H b <;> decide
    have he : start G H c = e := Classical.not_not.mp (hn ∘ (paired_starts G H h).mpr)
    subst e
    exact ⟨c,h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,h⟩

theorem baseJoined_start_iff (b : StackBand G.surface H.surface) :
    baseJoined G.surface H.surface b (start G H b) ↔ ∃ c, Step G H c b := by
  rw [joined_iff_paired]
  constructor
  · rintro ⟨⟨c,e⟩,h⟩
    have he : e = (start G H c).opposite := (Base.eq_opposite_iff_ne ..).mpr
      (Ne.symm ((paired_starts G H h).mp rfl))
    subst e
    exact ⟨c,paired_symm G H h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,paired_symm G H h⟩

end StackBand

end Turaev94.RibbonGraphs
