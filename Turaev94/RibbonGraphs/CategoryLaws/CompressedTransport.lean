/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.CollarStretch
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Transporting decorations in a compressed slab

Equality of the two endpoint maps on the closed slab identifies their full
differentials. Hence it transports positive transverse vectors, both bases
of a coupon, and each entry of either attachment list.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory
open scoped ContDiff

variable {F I : AmbientIsotopy} {a : ℝ}

/-- Endpoint agreement with a motion inside a compressed half of a stack. -/
def AmbientIsotopy.OnHalf (F I : AmbientIsotopy) (a : ℝ) : Prop :=
  EqOn (F.endpoint ∘ compressHeight a) (compressHeight a ∘ I.endpoint) slab

theorem AmbientIsotopy.OnHalf.image {S : Set Space} (h : F.OnHalf I a) (hs : S ⊆ slab) :
    F.endpoint '' (compressHeight a '' S) = compressHeight a '' (I.endpoint '' S) := by
  rw [image_image,image_image]
  exact image_congr (h.mono hs)

theorem AmbientIsotopy.OnHalf.tangent (h : F.OnHalf I a) (p v : Space) (hp : p ∈ slab) :
    F.tangentEndpoint (compressTangent a (p,v)) = compressTangent a (I.tangentEndpoint (p,v)) := by
  have unique : UniqueDiffOn ℝ slab := by
    have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
      ext x; simp only [slab,mem_prod,mem_univ,true_and,mem_ofPred_eq]
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
  have sm : ContDiff ℝ ∞ (compressHeight a) := by unfold compressHeight; fun_prop
  have cd := sm.differentiable (by decide)
  have hd := fderivWithin_congr' (𝕜 := ℝ) h hp
  rw [fderivWithin_eq_fderiv (unique _ hp) ((F.differentiable_endpoint.comp cd) p),
    fderivWithin_eq_fderiv (unique _ hp) ((cd.comp I.differentiable_endpoint) p),
    fderiv_comp p (F.differentiable_endpoint _) (cd _),
    fderiv_comp p (cd _) (I.differentiable_endpoint _)] at hd
  have hv := DFunLike.congr_fun hd v
  simp only [ContinuousLinearMap.comp_apply,compressHeight_derivative] at hv
  exact Prod.ext (h hp) hv

theorem AmbientIsotopy.OnHalf.oriented (h : F.OnHalf I a) (P : SmoothPatch) (hp : P.support ⊆ slab) :
    F.tangentEndpoint '' (compressTangent a '' P.orientedSupport) =
      compressTangent a '' (I.tangentEndpoint '' P.orientedSupport) := by
  rw [image_image,image_image]
  apply image_congr
  rintro ⟨p,v⟩ ⟨q,hq,he,_⟩
  exact h.tangent _ _ (hp ⟨q,hq,he⟩)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t u : List (SignedColor C)} {G H : ColoredRibbonSurface C r s}
    {L N : ColoredRibbonSurface C t u}

theorem AmbientIsotopy.OnHalf.coupon (h : F.OnHalf I a) (m : ColoredMatching I G H)
    {i j k} (b : CompressedCoupon G L a i j) (c : CompressedCoupon H N a (m.coupons i) k) :
    F.tangentEndpoint '' (L.surface.coupon j).orientedSupport = (N.surface.coupon k).orientedSupport ∧
    (∀ e, F.endpoint '' (L.surface.coupon j).base e = (N.surface.coupon k).base e) ∧
    (∀ e, (L.surface.attachmentImages j e).map (F.endpoint '' ·) = N.surface.attachmentImages k e) ∧
    (∀ e, L.surface.couponBoundary L.bandColor j e = N.surface.couponBoundary N.bandColor k e) ∧
    HEq (L.couponColor j) (N.couponColor k) := by
  have hs := (G.surface.coupon_subset i).trans (show G.surface.support ⊆ slab from fun _ hp ↦ G.surface.in_slab _ hp)
  refine ⟨?_,fun e ↦ ?_,fun e ↦ ?_,fun e ↦ (b.boundary e).symm.trans
    ((m.coupon_boundary i e).trans (c.boundary e)),b.color.symm.trans ((m.coupon_color i).trans c.color)⟩
  · rw [← b.orientation,h.oriented _ hs,m.coupon_surface,c.orientation]
  · rw [← b.bases,h.image (((G.surface.coupon i).base_subset_support e).trans hs),m.coupon_bases,c.bases]
  · rw [← b.attachments,← c.attachments,← m.coupon_attachments,List.map_map,List.map_map]
    apply List.map_congr_left
    intro S hS
    apply h.image
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS
    rintro p ⟨x,hx,rfl⟩
    exact hs ((G.surface.coupon i).base_subset_support e ⟨x,⟨(G.surface.interval i e j).left_pos.le.trans hx.1,
      hx.2.trans (G.surface.interval i e j).right_lt_one.le⟩,rfl⟩)

end Turaev94.RibbonGraphs

