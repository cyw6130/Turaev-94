/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackFrames
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedReading

/-!
# Reading compressed strips on a vertical stack

Transport a strip by identifying its feature and its ordinary neighbors on the
stack. If the two halves account for every event of the stack, their affine
height formulas put the two complete input lists in the required strict order.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {J : ColoredRibbonSurface C u v} {D : StandardProjection G} {P : StandardProjection J}

/-- The three identifications of a horizontal strip under a map of projected events. -/
structure StripTransport (m : Event G → Event J) (S : HorizontalSlice D) (M : HorizontalSlice P) : Prop where
  event : M.feature.event = m S.feature.event
  read : M.feature.read = S.feature.read
  left : M.leftContext.colors = S.leftContext.colors
  right : M.rightContext.colors = S.rightContext.colors

theorem Slices.exists_transport {a b : List (SignedColor C)} (d : Slices D a b) (m : Event G → Event J)
    (h : ∀ S : HorizontalSlice D, ∃ M : HorizontalSlice P, StripTransport m S M) :
    ∃ n : Slices P a b, n.events = d.events.map m ∧ n.readWord = d.readWord := by
  induction d with
  | vertical a => exact ⟨.vertical a,rfl,rfl⟩
  | step S rest ih =>
    obtain ⟨M,hs⟩ := h S
    obtain ⟨n,he,hw⟩ := ih
    obtain ⟨d,hd,hr⟩ := Slices.exists_step_read M _ _ S.feature.read.2.2 hs.left hs.right hs.read n
    exact ⟨d,hd.trans (congrArg₂ List.cons hs.event he),hr.trans (congrArg S.word.comp hw)⟩

variable {H : ColoredRibbonSurface C t u} {K : ColoredRibbonSurface C s u} {E : StandardProjection H}

/-- Geometric strip transport in each half yields a complete slicing of the stack.
The proof uses the full extent of every coupon at the separation plane. -/
theorem exists_comp_slicing (P : StandardProjection K) (d : SlicedProjection D) (e : SlicedProjection E)
    (hg : P.IsGeneric) (l : Event G → Event K) (r : Event H → Event K)
    (lo : ∀ S : HorizontalSlice D, ∃ M : HorizontalSlice P, StripTransport l S M)
    (hi : ∀ S : HorizontalSlice E, ∃ M : HorizontalSlice P, StripTransport r S M)
    (left : ∀ a, a.Occurs → (l a).lower P = a.lower D/2 ∧ (l a).upper P = a.upper D/2)
    (right : ∀ b, b.Occurs → (r b).lower P = 1/2+b.lower E/2 ∧ (r b).upper P = 1/2+b.upper E/2)
    (cover : ∀ c : Event K, c.Occurs → (∃ a, a.Occurs ∧ l a = c) ∨ (∃ b, b.Occurs ∧ r b = c)) :
    ∃ n : SlicedProjection P, WordEquiv false n.readWord (d.readWord.comp e.readWord) := by
  obtain ⟨p,hp,wp⟩ := d.slices.exists_transport l lo
  obtain ⟨q,hq,wq⟩ := e.slices.exists_transport r hi
  have consecutive : Consecutive p q := by
    constructor
    · intro c hc
      rw [hp,hq]
      rcases cover c hc with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
      · exact .inl (List.mem_map_of_mem ((d.complete a).mpr ha))
      · exact .inr (List.mem_map_of_mem ((e.complete b).mpr hb))
    · rw [hp,List.pairwise_map]
      apply d.ordered.imp_of_mem
      intro a b ha hb h
      rw [(left a ((d.complete _).mp ha)).2,(left b ((d.complete _).mp hb)).1]
      linarith
    · rw [hq,List.pairwise_map]
      apply e.ordered.imp_of_mem
      intro a b ha hb h
      rw [(right a ((e.complete _).mp ha)).2,(right b ((e.complete _).mp hb)).1]
      linarith
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (hp ▸ hx)
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hq ▸ hy)
      have he := (d.complete a).mp ha
      have hf := (e.complete b).mp hb
      rw [(left _ he).2,(right _ hf).1]
      linarith [(a.heights_interior D he).2.2,(b.heights_interior E hf).1.1]
  refine ⟨consecutive.slicing hg,?_⟩
  change WordEquiv false (p.append q).readWord _
  change WordEquiv false _ (d.slices.readWord.comp e.slices.readWord)
  rw [← wp,← wq]
  exact p.append_readWord q

end Turaev94.RibbonGraphs.StandardProjection
