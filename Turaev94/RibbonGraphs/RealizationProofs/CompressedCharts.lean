/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainCompression
public import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Vertical
import Turaev94.RibbonGraphs.CategoryLaws.PieceCollars

/-!
# Oriented patch data in the two halves of a stack

The derivative of height compression multiplies the vertical coordinate by one half and
preserves the sign of the oriented volume. A vertical band splits into its two compressed
halves, including their oriented transverse data at the seam.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

private theorem mem_verticalBand_orientedSupport_iff_support {n : ℕ} (i : Fin n) (dir : Base) (x : Space × Space) :
    x ∈ (verticalBand i dir).orientedSupport ↔ x.1 ∈ (verticalBand i dir).support ∧ x.2.2.1 < 0 := by
  rcases x with ⟨p, w⟩
  rw [mem_verticalBand_orientedSupport, mem_verticalBand_iff]
  tauto

theorem verticalBand_orientedSupport_split {n : ℕ} (i : Fin n) (dir : Base) :
    (verticalBand i dir).orientedSupport =
    compressTangent 0 '' (verticalBand i dir).orientedSupport ∪
      compressTangent (1/2) '' (verticalBand i dir).orientedSupport := by
  apply Subset.antisymm
  · rintro ⟨⟨x,y,z⟩,⟨u,v,w⟩⟩ h
    have mem (t w' : ℝ) : ((x,y,t),(u,v,w')) ∈ (verticalBand i dir).orientedSupport ↔
        (x,y,z) ∈ standardInterval i z ∧ t ∈ Icc 0 1 ∧ v < 0 := by
      rw [mem_verticalBand_orientedSupport_iff_support,mem_verticalBand_iff,mem_standardInterval_change_height (w := z)]
      simp only [and_assoc]
    obtain ⟨hx,hz,hv⟩ := (mem z w).1 h
    by_cases hhalf : z ≤ 1/2
    · left
      refine ⟨((x,y,2*z),(u,v,2*w)),(mem ..).2 ⟨hx,⟨by linarith [hz.1],by linarith⟩,hv⟩,?_⟩
      simp [compressTangent,compressHeight]
    · right
      refine ⟨((x,y,2*z-1),(u,v,2*w)),(mem ..).2 ⟨hx,⟨by linarith,by linarith [hz.2]⟩,hv⟩,?_⟩
      simp [compressTangent,compressHeight]
      ring
  · rintro x (⟨⟨⟨x',y',t⟩,⟨u',v',w'⟩⟩,h,rfl⟩ | ⟨⟨⟨x',y',t⟩,⟨u',v',w'⟩⟩,h,rfl⟩)
    all_goals
      rw [mem_verticalBand_orientedSupport_iff_support,mem_verticalBand_iff] at h ⊢
      refine ⟨⟨(mem_standardInterval_change_height ..).mp h.1.1,?_⟩,h.2⟩
      change _ + t/2 ∈ Icc 0 1
      constructor <;> linarith [h.1.2.1,h.1.2.2]

/-- An isotopy drawing the lower and upper charts of a through band carries exactly the
oriented support required by the joined component. -/
theorem AmbientIsotopy.image_verticalBand_of_halves {n : ℕ} (I : AmbientIsotopy) (i : Fin n)
    (dir : Base) (P Q : SmoothPatch)
    (lo : ∀ p ∈ unitSquare, I.endpoint (rectangleParam i (p.1,p.2/2)) = compressHeight 0 (P.param p))
    (hi : ∀ p ∈ unitSquare, I.endpoint (rectangleParam i (p.1,1/2+p.2/2)) = compressHeight (1/2) (Q.param p)) :
    I.tangentEndpoint '' (verticalBand i dir).orientedSupport =
      compressTangent 0 '' P.orientedSupport ∪ compressTangent (1/2) '' Q.orientedSupport := by
  have hparam (p) : (verticalBand i dir).param p = rectangleParam i (p.1,p.2) := rfl
  rw [verticalBand_orientedSupport_split i dir,image_union]
  apply congrArg₂ (fun U V : Set (Space × Space) ↦ U ∪ V)
  all_goals
    rw [← SmoothPatch.compress_orientedSupport,← SmoothPatch.compress_orientedSupport]
    apply I.image_orientedSupport
    · rintro _ ⟨p,hp,rfl⟩
      simp only [slab,mem_ofPred_eq,SmoothPatch.compress,Function.comp_apply,compressHeight,hparam,rectangleParam_apply]
      constructor <;> linarith [hp.2.1,hp.2.2]
    · intro p hp
      first
      | simpa only [Function.comp_apply,SmoothPatch.compress,compressHeight,hparam,rectangleParam_apply,zero_add] using lo p hp
      | simpa only [Function.comp_apply,SmoothPatch.compress,compressHeight,hparam,rectangleParam_apply] using hi p hp

end

end Turaev94.RibbonGraphs
