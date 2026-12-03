/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.JoinedBands
public import Turaev94.RibbonGraphs.Isotopy
public import Turaev94.RibbonGraphs.Vertical
import Turaev94.RibbonGraphs.CategoryProofs.IdentityHeight

/-!
# The underlying supports in the vertical identity laws

Stretching the lower or upper collar of an arbitrary ribbon surface carries
its support to the exact affine stack with vertical bands. The proof also
applies to empty boundary words.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function

private def slotAt (n : ℕ) (x y : ℝ) := ∃ i : Fin n, (x,y,0) ∈ standardInterval i 0

private theorem slotAt_iff {n : ℕ} (x y z : ℝ) :
    (∃ i : Fin n, (x,y,z) ∈ standardInterval i z) ↔ slotAt n x y :=
  exists_congr fun i ↦ mem_standardInterval_change_height i x y z 0

private theorem vertical_iff {n : ℕ} (dir : Fin n → Base) (x y z : ℝ) :
    (x,y,z) ∈ (verticalSurface dir).support ↔ slotAt n x y ∧ z ∈ Icc 0 1 := by
  rw [show (verticalSurface dir).support = (verticalPieces dir).support from rfl, mem_verticalPieces, slotAt_iff]

/-- Identify the image of a set under a height isotopy by comparing horizontal slices. -/
theorem AmbientIsotopy.image_eq_of_height_slices (I : AmbientIsotopy) {f : ℝ → ℝ} (hf : Surjective f)
    (h : ∀ p : Space, I.endpoint p = (p.1,p.2.1,f p.2.2)) {S K : Set Space}
    (he : ∀ x y z : ℝ, (x,y,f z) ∈ K ↔ (x,y,z) ∈ S) : I.endpoint '' S = K := by
  ext ⟨x,y,w⟩
  constructor
  · rintro ⟨⟨p,q,z⟩, hs, hw⟩
    rw [← hw, h]
    exact (he p q z).mpr hs
  · obtain ⟨z,rfl⟩ := hf w
    intro hp
    exact ⟨(x,y,z), (he x y z).mp hp, h _⟩

/-- Stretch the bottom collar to insert the identity on the source word. -/
theorem exists_ambientIsotopy_vertical_lower (G : RibbonSurface k l) (dir : Fin k → Base) :
    ∃ I : AmbientIsotopy, I.endpoint '' G.support = stackedSupport (verticalSurface dir) G := by
  obtain ⟨d,hd,hd',lo,_⟩ := G.collars
  obtain ⟨I,f,hI,mono,surj,h₀,affine⟩ := exists_bottom_collar_stretch hd (by linarith)
  refine ⟨I, I.image_eq_of_height_slices surj hI (fun x y z ↦ ?_)⟩
  have low (w : ℝ) (hw : w ∈ Icc 0 d) : (x,y,w) ∈ G.support ↔ slotAt k x y :=
    (lo (x,y,w) hw).trans (slotAt_iff x y w)
  rw [mem_stackedSupport_iff, vertical_iff]
  by_cases hdz : d ≤ z
  · rw [affine z hdz, show 2*(1/2+z/2)-1 = z by ring]
    exact or_iff_right_of_imp (fun h ↦ by linarith [h.2.2])
  by_cases hz : 0 ≤ z
  · rw [low z ⟨hz,le_of_not_ge hdz⟩]
    have f₀ := (mono.monotone hz).trans_eq' h₀
    have fd := (mono.monotone (le_of_not_ge hdz)).trans_eq (affine d le_rfl)
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact (low _ ⟨(G.in_slab _ h).1,by linarith⟩).1 h
    · intro h
      rcases le_total (2*f z) 1 with below|above
      · exact Or.inl ⟨h,by linarith,below⟩
      · exact Or.inr ((low _ ⟨by linarith,by linarith⟩).2 h)
  · have fneg := (mono (lt_of_not_ge hz)).trans_eq h₀
    constructor
    · rintro (h|h)
      · linarith [h.2.1]
      · linarith [(G.in_slab _ h).1]
    · intro h
      exact (hz (G.in_slab _ h).1).elim

/-- Stretch the top collar to insert the identity on the target word. -/
theorem exists_ambientIsotopy_vertical_upper (G : RibbonSurface k l) (dir : Fin l → Base) :
    ∃ I : AmbientIsotopy, I.endpoint '' G.support = stackedSupport G (verticalSurface dir) := by
  obtain ⟨d,hd,hd',_,hi⟩ := G.collars
  obtain ⟨I,f,hI,mono,surj,h₁,affine⟩ := exists_top_collar_stretch hd (by linarith)
  refine ⟨I, I.image_eq_of_height_slices surj hI (fun x y z ↦ ?_)⟩
  have high (w : ℝ) (hw : w ∈ Icc (1-d) 1) : (x,y,w) ∈ G.support ↔ slotAt l x y :=
    (hi (x,y,w) hw).trans (slotAt_iff x y w)
  rw [mem_stackedSupport_iff, vertical_iff]
  by_cases hdz : z ≤ 1-d
  · rw [affine z hdz, show 2*(z/2) = z by ring]
    exact or_iff_left_of_imp (fun h ↦ by linarith [h.2.1])
  by_cases hz : z ≤ 1
  · rw [high z ⟨le_of_not_ge hdz,hz⟩]
    have f₁ := (mono.monotone hz).trans_eq h₁
    have fd := (mono.monotone (le_of_not_ge hdz)).trans_eq' (affine (1-d) le_rfl)
    constructor
    · rintro (h|⟨h,_⟩)
      · exact (high _ ⟨by linarith,(G.in_slab _ h).2⟩).1 h
      · exact h
    · intro h
      rcases le_total (2*f z) 1 with below|above
      · exact Or.inl ((high _ ⟨by linarith,below⟩).2 h)
      · exact Or.inr ⟨h,by linarith,by linarith⟩
  · have fpos := (mono (lt_of_not_ge hz)).trans_eq' h₁
    constructor
    · rintro (h|h)
      · linarith [(G.in_slab _ h).2]
      · linarith [h.2.2]
    · intro h
      exact (hz (G.in_slab _ h).2).elim

end Turaev94.RibbonGraphs
