/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport
public import Turaev94.RibbonGraphs.CategoryLaws.LocalizedIsotopy

/-!
# Ambient motions in sheared slab coordinates

Conjugating by a height-dependent horizontal translation preserves the
boundary-fixing condition, including when the translation on a plane is
nonzero. Relative endpoint agreement on a sheared patch gives the required
differential transport at its boundary points.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

namespace AmbientIsotopy

/-- Express a slab isotopy in coordinates translated by a lateral shear. -/
noncomputable def inShear (I : AmbientIsotopy) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : AmbientIsotopy := by
  let f := lateralShift a
  let g := lateralShift (-a)
  have gf : LeftInverse g f := lateralShift_leftInverse a
  have fg : LeftInverse f g := by simpa only [neg_neg] using lateralShift_leftInverse (-a)
  have hf := contDiff_lateralShift ha
  have hg := contDiff_lateralShift ha.neg
  refine {
    forward := fun q ↦ f (I.forward (q.1,g q.2))
    backward := fun q ↦ f (I.backward (q.1,g q.2))
    smooth := hf.comp (I.smooth.comp (contDiff_fst.prodMk (hg.comp contDiff_snd)))
    smooth_inv := hf.comp (I.smooth_inv.comp (contDiff_fst.prodMk (hg.comp contDiff_snd)))
    maps_slab := fun t ht p hp ↦ I.maps_slab t ht (show g p ∈ slab from hp)
    inv_maps_slab := fun t ht p hp ↦ I.inv_maps_slab t ht (show g p ∈ slab from hp)
    left_inv := fun t ht p hp ↦ ?_
    right_inv := fun t ht p hp ↦ ?_
    start := fun p hp ↦ ?_
    fixed := fun t ht p hp ↦ ?_ }
  · rw [gf, I.left_inv t ht _ (show g p ∈ slab from hp), fg]
  · rw [gf, I.right_inv t ht _ (show g p ∈ slab from hp), fg]
  · rw [I.start _ (show g p ∈ slab from hp), fg]
  · rw [I.fixed t ht _ (show (g p).2.2 = 0 ∨ (g p).2.2 = 1 from hp), fg]

theorem forward_inShear (I : AmbientIsotopy) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (t : ℝ) (p : Space) :
    (I.inShear ha).forward (t,lateralShift a p) = lateralShift a (I.forward (t,p)) := by
  change lateralShift a (I.forward (t,lateralShift (-a) (lateralShift a p))) = _
  rw [lateralShift_leftInverse a p]

theorem track_inShear (I : AmbientIsotopy) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (K : Set Space) :
    (I.inShear ha).track (lateralShift a '' K) = lateralShift a '' I.track K := by
  ext p
  constructor
  · rintro ⟨⟨t,_⟩,⟨ht,⟨q,hq,rfl⟩⟩,rfl⟩
    exact ⟨I.forward (t,q),⟨(t,q),⟨ht,hq⟩,rfl⟩,(I.forward_inShear ha t q).symm⟩
  · rintro ⟨_,⟨⟨t,q⟩,⟨ht,hq⟩,rfl⟩,rfl⟩
    exact ⟨(t,lateralShift a q),⟨ht,mem_image_of_mem _ hq⟩,I.forward_inShear ha t q⟩

theorem tangentEndpoint_inShear (I : AmbientIsotopy) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (p : Space × Space) :
    (I.inShear ha).tangentEndpoint (lateralTangent a p) = lateralTangent a (I.tangentEndpoint p) := by
  have e : (I.inShear ha).endpoint ∘ lateralShift a = lateralShift a ∘ I.endpoint :=
    funext (I.forward_inShear ha 1)
  have hd := congrArg (fun f : Space → Space ↦ fderiv ℝ f p.1) e
  rw [fderiv_comp _ ((I.inShear ha).differentiable_endpoint _)
    ((contDiff_lateralShift ha).differentiable (by decide) _),
    fderiv_comp _ ((contDiff_lateralShift ha).differentiable (by decide) _) (I.differentiable_endpoint _),
    lateralShift_fderiv ha, lateralShift_fderiv ha] at hd
  exact Prod.ext (I.forward_inShear ha 1 _) (DFunLike.congr_fun hd p.2)

/-- Combine motions with disjoint compact tracks. Their endpoint germs agree with each of the
given motions on the corresponding input, relative to the slab. -/
theorem exists_of_disjoint_tracks (I J : AmbientIsotopy) {K H : Set Space}
    (k : IsCompact K) (h : IsCompact H) (hs : H ⊆ slab)
    (sep : Disjoint (I.track K) (J.track H)) : ∃ M : AmbientIsotopy,
      (∀ p ∈ K, M.endpoint =ᶠ[𝓝[slab] p] I.endpoint) ∧ ∀ p ∈ H, M.endpoint =ᶠ[𝓝[slab] p] J.endpoint := by
  obtain ⟨A,ka,ha⟩ := I.exists_localized_endpoint k (J.isCompact_track h).isClosed sep
  obtain ⟨B,hb,kb⟩ := J.exists_localized_endpoint h (I.isCompact_track k).isClosed sep.symm
  refine ⟨A.trans B,fun p hp ↦ ?_,fun p hp ↦ ?_⟩
  · have at_end : I.endpoint p ∈ I.track K := ⟨(1,p),⟨⟨zero_le_one,le_rfl⟩,hp⟩,rfl⟩
    have cont := I.differentiable_endpoint.continuous.continuousAt (x := p)
    exact ((ka p hp).fun_comp B.endpoint).trans
      (((kb _ at_end).comp_tendsto cont).filter_mono nhdsWithin_le_nhds)
  · have at_start : p ∈ J.track H := ⟨(0,p),⟨⟨le_rfl,zero_le_one⟩,hp⟩,J.start p (hs hp)⟩
    exact (((ha p at_start).filter_mono nhdsWithin_le_nhds).fun_comp B.endpoint).trans (hb p hp)

end AmbientIsotopy

end Turaev94.RibbonGraphs

