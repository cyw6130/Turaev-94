/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedAffineHeight

/-!
# Transport of ribbon charts through a slab isotopy

The inverse law on the closed slab suffices to transport rectangles, periodic
annuli and transverse fields. Each transported piece has exactly the image of
the old support and carries the differential image of its orientation.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift

/-- A collared ambient motion changing only height, with strictly positive height speed. -/
structure Deformation extends AmbientIsotopy where
  heightMap : ℝ → ℝ
  smooth_heightMap : ContDiff ℝ (⊤ : ℕ∞) heightMap
  speed : ∀ z, 0 < deriv heightMap z
  endpoint_eq : ∀ p, toAmbientIsotopy.endpoint p = (p.1,p.2.1,heightMap p.2.2)
  collared : toAmbientIsotopy.Collared
  fiberwise : ∀ t (p : Space), forward (t,p) = (p.1,p.2.1,(forward (t,(0,0,p.2.2))).2.2)

namespace Deformation

open Set Filter
open scoped ContDiff Topology

noncomputable section

variable (I : Deformation)

/-- The image chart of an immersed patch whose support lies in the slab. -/
def mapPatch (P : SmoothPatch) (hs : P.support ⊆ slab) : SmoothPatch where
  param := I.endpoint ∘ P.param
  smooth := (I.contDiff_timeMap 1).comp P.smooth
  immersion p hp := by
    rw [fderiv_comp p (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) p)]
    exact (I.fderiv_endpoint_injective (hs ⟨p,hp,rfl⟩)).comp (P.immersion p hp)

theorem mapPatch_support (P : SmoothPatch) (hs) :
    (I.mapPatch P hs).support = I.endpoint '' P.support :=
  (image_image I.endpoint P.param unitSquare).symm

theorem mapPatch_base (P : SmoothPatch) (hs) (e : Base) :
    (I.mapPatch P hs).base e = I.endpoint '' P.base e :=
  (image_image I.endpoint (fun x ↦ P.param (x,e.coordinate)) (Icc 0 1)).symm

theorem mapPatch_orientedSupport (P : SmoothPatch) (hs) :
    (I.mapPatch P hs).orientedSupport = I.tangentEndpoint '' P.orientedSupport :=
  (I.image_orientedSupport hs (fun _ _ ↦ rfl)).symm

/-- The terminal diffeomorphism preserves embeddings of rectangles on their closed domains. -/
def mapRectangle (P : Rectangle) (hs : P.support ⊆ slab) : Rectangle where
  toSmoothPatch := I.mapPatch P.toSmoothPatch hs
  embedding := fun x hx y hy he ↦ P.embedding hx hy (I.leftInvOn_endpoint.injOn
    (hs ⟨x,hx,rfl⟩) (hs ⟨y,hy,rfl⟩) he)

/-- Transport a band with its marked starting base. -/
def mapBand (B : Band) (hs : B.support ⊆ slab) : Band :=
  ⟨I.mapRectangle B.toRectangle hs,B.start⟩

/-- Transport a coupon with its original chart coordinates on each base. -/
def mapCoupon (P : Coupon) (hs : P.support ⊆ slab) : Coupon :=
  ⟨I.mapRectangle P.toRectangle hs⟩

/-- Transport the period-one chart of a directed annulus. -/
def mapAnnulus (A : Annulus) (hs : A.support ⊆ slab) : Annulus where
  toSmoothPatch := I.mapPatch A.toSmoothPatch hs
  periodic t ht s := congrArg I.endpoint (A.periodic t ht s)
  increasing := A.increasing
  embedding := fun x hx y hy he ↦ A.embedding hx hy (I.leftInvOn_endpoint.injOn
    (hs ⟨x,⟨⟨hx.1.1,hx.1.2.le⟩,hx.2⟩,rfl⟩) (hs ⟨y,⟨⟨hy.1.1,hy.1.2.le⟩,hy.2⟩,rfl⟩) he)

/-- Push forward an ambient vector field using the spatial differential. -/
def mapField (v : Space → Space) (p : Space) : Space :=
  let q := I.symm.endpoint p
  fderiv ℝ I.endpoint q (v q)

theorem continuousOn_mapField {S : Set Space} (hs : S ⊆ slab) {v : Space → Space}
    (hv : ContinuousOn v S) : ContinuousOn (I.mapField v) (I.endpoint '' S) := by
  have back := I.symm.differentiable_endpoint.continuous
  have hd : Continuous (fderiv ℝ I.endpoint) := (I.contDiff_timeMap 1).continuous_fderiv (by simp)
  apply ((hd.comp back).continuousOn).clm_apply
  apply hv.comp back.continuousOn
  rintro _ ⟨p,hp,rfl⟩
  simpa only [I.leftInvOn_endpoint (hs hp)] using hp

theorem mapPatch_positivelyOriented (P : SmoothPatch) (hs) {v : Space → Space}
    (hv : P.positivelyOriented v) : (I.mapPatch P hs).positivelyOriented (I.mapField v) := by
  intro p hp
  change 0 < orientedVolume (fderiv ℝ (I.endpoint ∘ P.param) p _)
    (fderiv ℝ (I.endpoint ∘ P.param) p _) (I.mapField v (I.endpoint (P.param p)))
  have hslab := hs (mem_image_of_mem P.param hp)
  rw [fderiv_comp p (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)]
  simp only [mapField, I.leftInvOn_endpoint hslab, ContinuousLinearMap.comp_apply,
    orientedVolume_map]
  exact mul_pos (I.spaceDet_endpoint_pos hslab) (hv p hp)

theorem mapField_boundary (h : I.toAmbientIsotopy.Collared) (v : Space → Space) {p : Space}
    (hp : p.2.2 = 0 ∨ p.2.2 = 1) : I.mapField v p = v p := by
  obtain ⟨δ,hδ,hh⟩ := h
  have hc : Continuous fun q : Space ↦ q.2.2 := continuous_snd.snd
  have he : I.endpoint =ᶠ[𝓝 p] id := by
    rcases hp with lo | hi
    · exact (hc.continuousAt.eventually_lt continuousAt_const (lo ▸ hδ)).mono
        fun q hq ↦ hh q (.inl hq)
    · have htop : 1-δ < p.2.2 := by rw [hi]; linarith
      exact (continuousAt_const.eventually_lt hc.continuousAt htop).mono fun q hq ↦ hh q (.inr hq)
  change fderiv ℝ I.endpoint (I.symm.endpoint p) (v (I.symm.endpoint p)) = v p
  have hb : I.symm.endpoint p = p := I.symm.fixed 1 ⟨zero_le_one, le_rfl⟩ p hp
  rw [hb,he.fderiv_eq,fderiv_id]
  rfl

/-- Pull a local smooth defining equation back by the inverse diffeomorphism. -/
theorem exists_defining_function_image {S : Set Space} (hs : S ⊆ slab) {p : Space} (hp : p ∈ S)
    {U : Set Space} (hU : IsOpen U) (hmem : p ∈ U) {g : Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hreg : fderiv ℝ g p ≠ 0) (hvan : ∀ x ∈ U ∩ S, g x = 0) :
    ∃ (V : Set Space) (f : Space → ℝ), IsOpen V ∧ I.endpoint p ∈ V ∧ ContDiff ℝ ∞ f ∧
      fderiv ℝ f (I.endpoint p) ≠ 0 ∧ ∀ x ∈ V ∩ I.endpoint '' S, f x = 0 := by
  refine ⟨I.symm.endpoint ⁻¹' U, g ∘ I.symm.endpoint,
    hU.preimage I.symm.differentiable_endpoint.continuous,
    (show I.symm.endpoint (I.endpoint p) ∈ U by rwa [I.leftInvOn_endpoint (hs hp)]),
    hg.comp (I.symm.contDiff_timeMap 1),?_,?_⟩
  · rw [fderiv_comp _ (hg.differentiable (by decide) _) (I.symm.differentiable_endpoint _),
      I.leftInvOn_endpoint (hs hp)]
    intro hzero
    apply hreg
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := I.symm.fderiv_endpoint_surjective
      (I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ (hs hp)) v
    exact DFunLike.congr_fun hzero w
  · rintro _ ⟨hV,⟨q,hq,rfl⟩⟩
    change I.symm.endpoint (I.endpoint q) ∈ U at hV
    simpa only [Function.comp_apply,I.leftInvOn_endpoint (hs hq)] using
      hvan _ ⟨I.leftInvOn_endpoint (hs hq) ▸ hV,hq⟩

end

end Deformation

end Turaev94.RibbonGraphs.HeightShift
