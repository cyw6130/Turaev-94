/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedAssembly
public import Turaev94.RibbonGraphs.RealizationProofs.CompressedCharts

/-!
# Blackboard framing across a vertical seam

The oriented support, including its positive transverse half-spaces, determines
blackboard framing. For a compact blackboard patch all vectors in a neighborhood
of the positive depth direction are excluded. This exclusion passes to a finite
union of compressed pieces, including open chains that close into annuli.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

noncomputable section

private def ExcludesDepth (S : Set (Space × Space)) :=
  ∀ᶠ v in 𝓝 ((0,1,0) : Space), ∀ p, (p,v) ∉ S

private theorem excludesDepth_iUnion {ι : Type*} [Finite ι] {S : ι → Set (Space × Space)}
    (h : ∀ i, ExcludesDepth (S i)) : ExcludesDepth (⋃ i, S i) := by
  filter_upwards [eventually_all.mpr h] with v hv p
  exact fun he ↦ by obtain ⟨i,hi⟩ := mem_iUnion.mp he; exact hv i p hi

private theorem volume_depth (a b : Space) : orientedVolume a b (0,1,0) = -pictureArea (picture a) (picture b) := by
  dsimp [orientedVolume,pictureArea,picture]
  ring

private theorem excludesDepth_of_blackboard {P : SmoothPatch} (h : P.IsBlackboard) : ExcludesDepth P.orientedSupport := by
  let A (p : ℝ × ℝ) := fderiv ℝ P.param p (1,0)
  let B (p : ℝ × ℝ) := fderiv ℝ P.param p (0,1)
  have d := P.smooth.continuous_fderiv (by simp)
  have ca : Continuous A := d.clm_apply continuous_const
  have cb : Continuous B := d.clm_apply continuous_const
  have vol : Continuous (fun q : Space × (ℝ × ℝ) ↦ orientedVolume (A q.2) (B q.2) q.1) := by
    unfold orientedVolume
    fun_prop
  have hu : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have near : ∀ᶠ v in 𝓝 ((0,1,0) : Space), ∀ p ∈ unitSquare, orientedVolume (A p) (B p) v < 0 := by
    apply hu.eventually_forall_of_forall_eventually
    intro p hp
    apply vol.continuousAt.eventually_lt continuousAt_const
    exact (volume_depth ..).trans_lt (neg_neg_of_pos (h p hp))
  filter_upwards [near] with v hv x
  rintro ⟨p,hp,_,hpos⟩
  exact (hv p hp).not_gt hpos

private theorem blackboard_of_excludesDepth {P : SmoothPatch} (h : ExcludesDepth P.orientedSupport)
    (o : ∀ p ∈ unitSquare, ∃ v, 0 < orientedVolume (fderiv ℝ P.param p (1,0)) (fderiv ℝ P.param p (0,1)) v) :
    P.IsBlackboard := by
  intro p hp
  let a := fderiv ℝ P.param p (1,0)
  let b := fderiv ℝ P.param p (0,1)
  obtain ⟨v,hv⟩ := o p hp
  change 0 < orientedVolume a b v at hv
  change 0 < pictureArea (picture a) (picture b)
  by_contra! nonpos
  have lim : Tendsto (fun t : ℝ ↦ ((0,1,0) : Space) + t • v) (𝓝[>] 0) (𝓝 (0,1,0)) := by
    have c : Continuous (fun t : ℝ ↦ ((0,1,0) : Space) + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using (c.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,ht,hp'⟩ := ((lim.eventually h).and self_mem_nhdsWithin).exists
  apply ht (P.param p)
  refine ⟨p,hp,rfl,?_⟩
  have eq : orientedVolume a b (((0,1,0) : Space) + t • v) =
      orientedVolume a b (0,1,0) + t*orientedVolume a b v := by
    simp [orientedVolume]; ring
  rw [eq,volume_depth]
  exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr nonpos) (mul_pos hp' hv)

theorem SmoothPatch.IsBlackboard.compress {P : SmoothPatch} (h : P.IsBlackboard) (a : ℝ) : (P.compress a).IsBlackboard := by
  intro p hp
  change 0 < pictureArea (picture (fderiv ℝ (compressHeight a ∘ P.param) p (1,0)))
    (picture (fderiv ℝ (compressHeight a ∘ P.param) p (0,1)))
  rw [fderiv_comp p (hasFDerivAt_compressHeight a _).differentiableAt (P.smooth.differentiable (by decide) _),
    (hasFDerivAt_compressHeight a _).fderiv]
  simp only [ContinuousLinearMap.comp_apply,compressLinear_apply,pictureArea,picture]
  have hb := h p hp
  dsimp only [pictureArea,picture] at hb
  linarith only [hb]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C t u}
    {K : ColoredRibbonSurface C s u}

private theorem excludes_joined (D : StandardProjection G) (E : StandardProjection H)
    (j : JoinedBand G.surface H.surface) : ExcludesDepth (joinedOrientation G H j) := by
  apply excludesDepth_iUnion
  rintro ⟨b|b,_⟩
  · exact (SmoothPatch.compress_orientedSupport ..) ▸ excludesDepth_of_blackboard ((D.band_blackboard b).compress 0)
  · exact (SmoothPatch.compress_orientedSupport ..) ▸ excludesDepth_of_blackboard ((E.band_blackboard b).compress (1/2))

/-- Every chart of every stack representative carries the blackboard framing of its
input charts, including the periodic chart of a newly closed component. -/
theorem StackedRepresentative.isBlackboard (S : StackedRepresentative G H K) (D : StandardProjection G) (E : StandardProjection H) :
    (∀ b, (K.surface.band b).IsBlackboard) ∧ (∀ a, (K.surface.annulus a).IsBlackboard) ∧ ∀ q, (K.surface.coupon q).IsBlackboard := by
  obtain ⟨v,_,ob,oa,oc,_⟩ := K.surface.orientation
  refine ⟨fun b ↦ blackboard_of_excludesDepth ?_ (fun p hp ↦ ⟨_,ob b p hp⟩),
    fun a ↦ blackboard_of_excludesDepth ?_ (fun p hp ↦ ⟨_,oa a p hp⟩),
    fun q ↦ blackboard_of_excludesDepth ?_ (fun p hp ↦ ⟨_,oc q p hp⟩)⟩
  · obtain ⟨j,rfl⟩ := S.bands.surjective b
    rw [S.band_orientation]
    exact excludes_joined D E j.val
  · obtain ⟨(a|a)|j,rfl⟩ := S.annuli.surjective a
    · rw [(S.lower_annulus a).1,← SmoothPatch.compress_orientedSupport]
      exact excludesDepth_of_blackboard ((D.annulus_blackboard a).compress 0)
    · rw [(S.upper_annulus a).1,← SmoothPatch.compress_orientedSupport]
      exact excludesDepth_of_blackboard ((E.annulus_blackboard a).compress (1/2))
    · rw [S.joined_annulus_orientation]; exact excludes_joined D E j.val
  · obtain ⟨q|q,rfl⟩ := S.coupons.surjective q
    · rw [← (S.lower_coupon q).orientation,← SmoothPatch.compress_orientedSupport]
      exact excludesDepth_of_blackboard ((D.coupon_blackboard q).compress 0)
    · rw [← (S.upper_coupon q).orientation,← SmoothPatch.compress_orientedSupport]
      exact excludesDepth_of_blackboard ((E.coupon_blackboard q).compress (1/2))

end

end Turaev94.RibbonGraphs
