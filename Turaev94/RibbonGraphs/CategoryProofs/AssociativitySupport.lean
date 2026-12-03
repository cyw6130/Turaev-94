/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
import Turaev94.RibbonGraphs.CategoryProofs.AssociativityHeight
import Turaev94.RibbonGraphs.CategoryProofs.IdentitySupport

/-!
# Ambient isotopy between the two geometric bracketings of a stack

Each interior layer is taken to its counterpart by an affine height change.
In the four transition regions the corresponding horizontal sections are the same
boundary intervals. This identifies the embedded supports for arbitrary input graphs.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function

private theorem mem_stack_split (A : RibbonSurface k l) (B : RibbonSurface l m) (x y z : ℝ) :
    (x,y,z) ∈ stackedSupport A B ↔
      if z ≤ 1/2 then (x,y,2*z) ∈ A.support else (x,y,2*z-1) ∈ B.support := by
  rw [mem_stackedSupport_iff]
  split_ifs with h
  · apply or_iff_left_of_imp
    intro hb
    have h₀ : 0 ≤ 2*z-1 := (B.in_slab _ hb).1
    rw [show 2*z-1 = 0 by linarith] at hb
    rw [show 2*z = 1 by linarith, A.mem_top_iff]
    obtain ⟨i,hi⟩ := (B.mem_bottom_iff x y).mp hb
    exact ⟨i,(mem_standardInterval_change_height i x y 0 1).mp hi⟩
  · exact or_iff_right_of_imp (fun ha ↦ by have h₁ : 2*z ≤ 1 := (A.in_slab _ ha).2; linarith)

private def slots (n : ℕ) (x y : ℝ) := ∃ i : Fin n, (x,y,0) ∈ standardInterval i 0

private theorem slot_iff {n : ℕ} (x y z : ℝ) :
    (∃ i : Fin n, (x,y,z) ∈ standardInterval i z) ↔ slots n x y :=
  exists_congr fun i ↦ mem_standardInterval_change_height i x y z 0

/-- A relative ambient height isotopy identifies the supports of both bracketings. -/
theorem exists_ambientIsotopy_stack_assoc (G : RibbonSurface k l) (H : RibbonSurface l m)
    (K : RibbonSurface m n) (GH : RibbonSurface k m) (HK : RibbonSurface l n)
    (hGH : GH.support = stackedSupport G H) (hHK : HK.support = stackedSupport H K) :
    ∃ I : AmbientIsotopy, I.endpoint '' stackedSupport GH K = stackedSupport G HK := by
  obtain ⟨a,ha,ha',gl,gu⟩ := G.collars
  obtain ⟨b,hb,_,hl,hu⟩ := H.collars
  obtain ⟨c,hc,_,kl,ku⟩ := K.collars
  let d := min a (min b c)/32
  have hd : 0 < d := div_pos (lt_min ha (lt_min hb hc)) (by norm_num)
  have da : 32*d ≤ a := by dsimp [d]; linarith [min_le_left a (min b c)]
  have db : 32*d ≤ b := by dsimp [d]; linarith [(min_le_right a (min b c)).trans (min_le_left b c)]
  have dc : 32*d ≤ c := by dsimp [d]; linarith [(min_le_right a (min b c)).trans (min_le_right b c)]
  have hd' : d < 1/32 := by linarith
  obtain ⟨I,f,hI,hf,surj,out,first,middle,last⟩ := exists_associativity_height hd hd'
  have bnd (x y : ℝ) (hxy : x ≤ y) := hf.monotone hxy
  have f₀ := out 0 (Or.inl (by linarith))
  have f₁ := out 1 (Or.inr (by linarith))
  have F₁ := first (3*d) ⟨le_rfl,by linarith⟩
  have F₂ := first (1/4-d) ⟨by linarith,le_rfl⟩
  have F₃ := middle (1/4+d) ⟨le_rfl,by linarith⟩
  have F₄ := middle (1/2-d) ⟨by linarith,le_rfl⟩
  have F₅ := last (1/2+d) ⟨le_rfl,by linarith⟩
  have F₆ := last (1-4*d) ⟨by linarith,le_rfl⟩
  refine ⟨I,I.image_eq_of_height_slices surj hI (fun x y z ↦ ?_)⟩
  simp only [mem_stack_split, hGH, hHK]
  have bottomG (w : ℝ) (h : w ∈ Icc 0 a) := (gl (x,y,w) h).trans (slot_iff x y w)
  have upperG (w : ℝ) (h : w ∈ Icc (1-a) 1) := (gu (x,y,w) h).trans (slot_iff x y w)
  have bottomH (w : ℝ) (h : w ∈ Icc 0 b) := (hl (x,y,w) h).trans (slot_iff x y w)
  have upperH (w : ℝ) (h : w ∈ Icc (1-b) 1) := (hu (x,y,w) h).trans (slot_iff x y w)
  have bottomK (w : ℝ) (h : w ∈ Icc 0 c) := (kl (x,y,w) h).trans (slot_iff x y w)
  have upperK (w : ℝ) (h : w ∈ Icc (1-c) 1) := (ku (x,y,w) h).trans (slot_iff x y w)
  by_cases neg : z ≤ 0
  · rw [out z (Or.inl (by linarith))]
    simp only [ite_eq_left (show z ≤ 1/2 by linarith), ite_eq_left (show 2*z ≤ 1/2 by linarith)]
    rcases neg.lt_or_eq with h|rfl
    · constructor <;> intro hmem <;> have := (G.in_slab _ hmem).1 <;> exfalso <;> change 0 ≤ _ at this <;> linarith
    · simp
  by_cases lo : z ≤ 3*d
  · have low := bnd _ _ (le_of_not_ge neg)
    have high := bnd _ _ lo
    simp only [ite_eq_left (show f z ≤ 1/2 by linarith),ite_eq_left (show z ≤ 1/2 by linarith),
      ite_eq_left (show 2*z ≤ 1/2 by linarith)]
    rw [bottomG _ ⟨by linarith,by linarith⟩,bottomG _ ⟨by linarith,by linarith⟩]
  by_cases g : z ≤ 1/4-d
  · rw [first z ⟨le_of_not_ge lo,g⟩]
    simp only [ite_eq_left (show 2*z ≤ 1/2 by linarith),ite_eq_left (show z ≤ 1/2 by linarith)]
  by_cases gh : z ≤ 1/4+d
  · have low := bnd _ _ (le_of_not_ge g)
    have high := bnd _ _ gh
    simp only [ite_eq_left (show z ≤ 1/2 by linarith),ite_eq_left (show 2*f z-1 ≤ 1/2 by linarith)]
    split_ifs
    · rw [upperG _ ⟨by linarith,by linarith⟩,upperG _ ⟨by linarith,by linarith⟩]
    · rw [upperG _ ⟨by linarith,by linarith⟩,bottomH _ ⟨by linarith,by linarith⟩]
    · rw [bottomH _ ⟨by linarith,by linarith⟩,upperG _ ⟨by linarith,by linarith⟩]
    · rw [bottomH _ ⟨by linarith,by linarith⟩,bottomH _ ⟨by linarith,by linarith⟩]
  by_cases h : z ≤ 1/2-d
  · rw [middle z ⟨le_of_not_ge gh,h⟩]
    simp only [ite_eq_right (show ¬z+1/4 ≤ 1/2 by linarith),ite_eq_right (show ¬2*z ≤ 1/2 by linarith),
      ite_eq_left (show z ≤ 1/2 by linarith),ite_eq_left (show 2*(z+1/4)-1 ≤ 1/2 by linarith)]
    ring_nf
  by_cases hk : z ≤ 1/2+d
  · have low := bnd _ _ (le_of_not_ge h)
    have high := bnd _ _ hk
    simp only [ite_eq_right (show ¬ f z ≤ 1/2 by linarith),ite_eq_right (show ¬ 2*z ≤ 1/2 by linarith)]
    split_ifs
    · rw [upperH _ ⟨by linarith,by linarith⟩,upperH _ ⟨by linarith,by linarith⟩]
    · rw [upperH _ ⟨by linarith,by linarith⟩,bottomK _ ⟨by linarith,by linarith⟩]
    · rw [bottomK _ ⟨by linarith,by linarith⟩,upperH _ ⟨by linarith,by linarith⟩]
    · rw [bottomK _ ⟨by linarith,by linarith⟩,bottomK _ ⟨by linarith,by linarith⟩]
  by_cases j : z ≤ 1-4*d
  · rw [last z ⟨le_of_not_ge hk,j⟩]
    simp only [ite_eq_right (show ¬ z ≤ 1/2 by linarith), ite_eq_right (show ¬ z/2+1/2 ≤ 1/2 by linarith),
      ite_eq_right (show ¬ 2*(z/2+1/2)-1 ≤ 1/2 by linarith)]
    ring_nf
  by_cases pos : 1 ≤ z
  · rw [out z (Or.inr (by linarith))]
    simp only [ite_eq_right (show ¬ z ≤ 1/2 by linarith),ite_eq_right (show ¬ 2*z-1 ≤ 1/2 by linarith)]
    rcases pos.lt_or_eq with h|rfl
    · constructor <;> intro hmem <;> have := (K.in_slab _ hmem).2 <;> exfalso <;> change _ ≤ 1 at this <;> linarith
    · norm_num
  · have low := bnd _ _ (le_of_not_ge j)
    have high := bnd _ _ (le_of_not_ge pos)
    simp only [ite_eq_right (show ¬ z ≤ 1/2 by linarith),ite_eq_right (show ¬ f z ≤ 1/2 by linarith),
      ite_eq_right (show ¬ 2*f z-1 ≤ 1/2 by linarith)]
    rw [upperK _ ⟨by linarith,by linarith⟩,upperK _ ⟨by linarith,by linarith⟩]

end Turaev94.RibbonGraphs
