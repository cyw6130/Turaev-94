/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Stacking
import Turaev94.RibbonGraphs.Vertical
import Mathlib.Tactic.Tauto

/-!
# Components of the bands joined by vertical stacking

At the common boundary two bases with the same slot become a seam in the interior of a
single strip. Follow these actual incidences to group the compressed band pieces. The support
of each group is the union of its embedded pieces. A group with no unglued base is closed.
The original annuli and coupons keep their own supports.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

noncomputable section

variable (G : RibbonSurface k l) (H : RibbonSurface l m)

/-- The band pieces of the two graphs prior to joining their coinciding bases. -/
abbrev StackBand := Fin G.bands ⊕ Fin H.bands

/-- The seam at a common boundary interval joins these two band pieces. -/
def meetsAtSeam (b c : StackBand G H) : Prop :=
  ∃ i : Fin l, b = Sum.inl (G.ends.symm (.output i)).1 ∧ c = Sum.inr (H.ends.symm (.input i)).1

/-- Equivalence of band pieces by crossing finitely many of the actual seams. -/
def joinedBandSetoid : Setoid (StackBand G H) :=
  Relation.EqvGen.setoid (meetsAtSeam G H)

/-- Connected components of the joined band pieces, excluding original annuli and coupons. -/
abbrev JoinedBand := Quotient (joinedBandSetoid G H)

/-- The joined component to which an original band contributes. -/
def joinedComponent (b : StackBand G H) : JoinedBand G H := Quotient.mk _ b

/-- Each joint belongs to a single joined component. -/
theorem joinedComponent_eq_at_seam (i : Fin l) :
    joinedComponent G H (.inl (G.ends.symm (.output i)).1) =
      joinedComponent G H (.inr (H.ends.symm (.input i)).1) :=
  Quotient.sound (.rel _ _ ⟨i,rfl,rfl⟩)

/-- Image of an original band under the height compression of its half of the stack. -/
def compressedBand : StackBand G H → Set Space
  | .inl b => compressHeight 0 '' (G.band b).support
  | .inr c => compressHeight (1/2) '' (H.band c).support

/-- The surface swept out by the band pieces of one component. -/
def JoinedBand.support (A : JoinedBand G H) : Set Space :=
  ⋃ b : {b : StackBand G H // joinedComponent G H b = A}, compressedBand G H b.val

theorem JoinedBand.isCompact_support (A : JoinedBand G H) : IsCompact (A.support G H) := by
  apply isCompact_iUnion
  rintro ⟨(b|c),_⟩
  · exact (G.band b).isCompact_support.image (by unfold compressHeight; fun_prop)
  · exact (H.band c).isCompact_support.image (by unfold compressHeight; fun_prop)

/-- Whether a particular base is attached at the interior seam. -/
def baseJoined (b : StackBand G H) (e : Base) : Prop :=
  match b with
  | .inl a => ∃ i, G.ends (a,e) = .output i
  | .inr c => ∃ i, H.ends (c,e) = .input i

/-- A closed component has every one of its band bases joined at the interface. -/
def JoinedBand.IsClosed (A : JoinedBand G H) : Prop :=
  ∀ b, joinedComponent G H b = A → ∀ e, baseJoined G H b e

/-- Each remaining base is either an exterior boundary interval or a coupon attachment. -/
theorem base_not_joined_iff (b : StackBand G H) (e : Base) :
    ¬ baseJoined G H b e ↔
      match b with
      | .inl a => (∃ i, G.ends (a,e) = .input i) ∨ ∃ q side j, G.ends (a,e) = .coupon q side j
      | .inr c => (∃ j, H.ends (c,e) = .output j) ∨ ∃ q side i, H.ends (c,e) = .coupon q side i := by
  cases b with
  | inl a =>
    simp only [baseJoined]
    cases G.ends (a,e) <;> simp
  | inr c =>
    simp only [baseJoined]
    cases H.ends (c,e) <;> simp

/-- A coupon-free cup followed by a coupon-free cap has only closed joined components. -/
theorem joinedBand_isClosed_of_no_outer_ports
    (G : RibbonSurface 0 l) (H : RibbonSurface l 0) (g : G.coupons = 0) (h : H.coupons = 0)
    (A : JoinedBand G H) : A.IsClosed G H := by
  rintro (b|c) _ e
  · cases ha : G.ends (b,e) with
    | input i => exact i.elim0
    | output i => exact ⟨i,ha⟩
    | coupon q _ _ => exact Fin.elim0 (Fin.cast g q)
  · cases ha : H.ends (c,e) with
    | input i => exact ⟨i,ha⟩
    | output j => exact j.elim0
    | coupon q _ _ => exact Fin.elim0 (Fin.cast h q)

/-- Every point swept out by an original band belongs to its assigned component's
support in the assembled subset. -/
theorem compressedBand_subset_joinedComponent_support (b : StackBand G H) :
    compressedBand G H b ⊆ (joinedComponent G H b).support G H :=
  subset_iUnion (fun c : {c : StackBand G H // joinedComponent G H c = joinedComponent G H b} ↦
    compressedBand G H c.val) ⟨b,rfl⟩

/-- The boundary intervals are carried by unique original bands. -/
theorem boundary_band_eq (G : RibbonSurface k l) (b : Fin G.bands) {x y z : ℝ}
    (hb : (x,y,z) ∈ (G.band b).support) (c : Fin G.bands) (e : Base)
    (h : (x,y,z) ∈ (G.band c).base e) : b = c := by
  by_contra hn
  exact Set.disjoint_left.mp (G.disjoint_bands hn) hb ((G.band c).base_subset_support e h)

/-- An intersection between compressed bands from opposite halves occurs only at the
designated joint interval of these two bands. -/
theorem meetsAtSeam_of_mem_compressedBand {b : Fin G.bands} {c : Fin H.bands} {p : Space}
    (hb : p ∈ compressedBand G H (.inl b)) (hc : p ∈ compressedBand G H (.inr c)) :
    meetsAtSeam G H (.inl b) (.inr c) := by
  rcases p with ⟨x,y,z⟩
  have hb' := (mem_compressHeight_image 0 _ x y z).1 hb
  have hc' := (mem_compressHeight_image (1/2) _ x y z).1 hc
  have lo : (x,y,2*(z-0)) ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hb'⟩))
  have hi : (x,y,2*(z-1/2)) ∈ H.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨c,hc'⟩))
  have h₁ : 2*(z-0) = 1 := by
    have h₀ : 0 ≤ 2*(z-1/2) := (H.in_slab _ hi).1
    have h₁' : 2*(z-0) ≤ 1 := (G.in_slab _ lo).2
    linarith
  have h₀ : 2*(z-1/2) = 0 := by linarith
  rw [h₁] at hb' lo
  rw [h₀] at hc' hi
  obtain ⟨i,hI⟩ := (G.mem_top_iff x y).1 lo
  have hI' := (mem_standardInterval_change_height i x y 1 0).1 hI
  let ge := G.ends.symm (.output i)
  let he := H.ends.symm (.input i)
  have hg : G.ends (ge.1,ge.2) = .output i := G.ends.apply_symm_apply _
  have hh : H.ends (he.1,he.2) = .input i := H.ends.apply_symm_apply _
  have gb := boundary_band_eq G b hb' ge.1 ge.2 (by rwa [G.base_eq, hg])
  have hc'' := boundary_band_eq H c hc' he.1 he.2 (by rwa [H.base_eq, hh])
  exact ⟨i, congrArg Sum.inl gb, congrArg Sum.inr hc''⟩

/-- No geometric contact can join band pieces outside the combinatorial component given
by their identified bases. -/
theorem joinedComponent_eq_of_inter {b c : StackBand G H} {p : Space}
    (hb : p ∈ compressedBand G H b) (hc : p ∈ compressedBand G H c) :
    joinedComponent G H b = joinedComponent G H c := by
  rcases p with ⟨x,y,z⟩
  cases b with
  | inl b =>
    cases c with
    | inl c =>
      have hb' := (mem_compressHeight_image 0 _ x y z).1 hb
      have hc' := (mem_compressHeight_image 0 _ x y z).1 hc
      by_cases h : b = c
      · rw [h]
      · exact (Set.disjoint_left.mp (G.disjoint_bands h) hb' hc').elim
    | inr c => exact Quotient.sound (.rel _ _ (meetsAtSeam_of_mem_compressedBand G H hb hc))
  | inr b =>
    cases c with
    | inl c =>
      symm
      exact Quotient.sound (.rel _ _ (meetsAtSeam_of_mem_compressedBand G H hc hb))
    | inr c =>
      have hb' := (mem_compressHeight_image (1/2) _ x y z).1 hb
      have hc' := (mem_compressHeight_image (1/2) _ x y z).1 hc
      by_cases h : b = c
      · rw [h]
      · exact (Set.disjoint_left.mp (H.disjoint_bands h) hb' hc').elim

theorem JoinedBand.disjoint_support {A B : JoinedBand G H} (h : A ≠ B) :
    Disjoint (A.support G H) (B.support G H) := by
  rw [Set.disjoint_left]
  intro p ha hb
  obtain ⟨⟨a,rfl⟩,ha⟩ := mem_iUnion.mp ha
  obtain ⟨⟨b,rfl⟩,hb⟩ := mem_iUnion.mp hb
  exact h (joinedComponent_eq_of_inter G H ha hb)

/-- Collecting a stack by joined band components recovers its entire geometric support. -/
theorem stackedSupport_eq_union_joinedBands :
    stackedSupport G H =
      (⋃ A : JoinedBand G H, A.support G H) ∪
      (⋃ a, compressHeight 0 '' (G.annulus a).support) ∪
      (⋃ q, compressHeight 0 '' (G.coupon q).support) ∪
      (⋃ a, compressHeight (1/2) '' (H.annulus a).support) ∪
      (⋃ q, compressHeight (1/2) '' (H.coupon q).support) := by
  have bands : (⋃ A : JoinedBand G H, A.support G H) =
      (⋃ b, compressHeight 0 '' (G.band b).support) ∪
      (⋃ c, compressHeight (1/2) '' (H.band c).support) := by
    ext p
    simp only [JoinedBand.support, mem_iUnion, mem_union]
    constructor
    · rintro ⟨_,⟨(b|c),_⟩,hb⟩
      · exact Or.inl ⟨b,hb⟩
      · exact Or.inr ⟨c,hb⟩
    · rintro (⟨b,hb⟩|⟨c,hc⟩)
      · exact ⟨_,⟨.inl b,rfl⟩,hb⟩
      · exact ⟨_,⟨.inr c,rfl⟩,hc⟩
  rw [bands]
  ext p
  simp only [stackedSupport, RibbonPieces.support, image_union, image_iUnion, mem_union]
  tauto

end

end Turaev94.RibbonGraphs
