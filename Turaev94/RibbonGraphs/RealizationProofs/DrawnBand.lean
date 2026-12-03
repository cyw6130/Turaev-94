/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
public import Turaev94.RibbonGraphs.Elementary

/-!
# Bands obtained by applying an ambient isotopy to a vertical diagram

The terminal diffeomorphism embeds each rectangular chart and preserves both its orientation
and its boundary intervals. The depth coordinate pulled back by the inverse diffeomorphism
is a regular defining function for all the image bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter
open scoped ContDiff Topology

noncomputable section

variable (I : AmbientIsotopy) {n : ℕ}

theorem fderiv_endpoint_injective {p : Space} (hp : p ∈ slab) : Function.Injective (fderiv ℝ I.endpoint p) := by
  intro v w h
  have hl (u : Space) := congrArg Prod.snd (I.leftInvOn_tangentEndpoint (x := (p,u)) hp)
  change ∀ u, fderiv ℝ I.symm.endpoint (I.endpoint p) (fderiv ℝ I.endpoint p u) = u at hl
  rw [← hl v,← hl w,h]

private theorem rectangle_mem_slab (i : Fin n) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    rectangleParam i p ∈ slab := by
  obtain ⟨s,t⟩ := p
  rw [rectangleParam_apply]
  exact hp.2

/-- Image chart of one straight vertical band under the terminal map. -/
def drawnBand (i : Fin n) (dir : Base) : Band where
  param := I.endpoint ∘ rectangleParam i
  smooth := (I.smooth.comp (contDiff_const.prodMk contDiff_id)).comp (verticalBand i dir).smooth
  immersion p hp := by
    rw [fderiv_comp p (I.differentiable_endpoint _) (show DifferentiableAt ℝ (rectangleParam i) p from (verticalBand i dir).smooth.differentiable (by simp) p)]
    apply Function.Injective.comp (I.fderiv_endpoint_injective ?_) ((verticalBand i dir).immersion p hp)
    exact rectangle_mem_slab i hp
  embedding := by
    intro p hp q hq he
    apply (verticalBand i dir).embedding hp hq
    apply I.leftInvOn_endpoint.injOn _ _ he
    · exact rectangle_mem_slab i hp
    · exact rectangle_mem_slab i hq
  start := dir

theorem drawnBand_support (i : Fin n) (dir : Base) :
    (I.drawnBand i dir).support = I.endpoint '' (verticalBand i dir).support :=
  (image_image I.endpoint (rectangleParam i) unitSquare).symm

theorem drawnBand_orientedSupport (i : Fin n) (dir : Base) :
    (I.drawnBand i dir).orientedSupport = I.tangentEndpoint '' (verticalBand i dir).orientedSupport := by
  apply Eq.symm
  apply I.image_orientedSupport _ (fun _ _ ↦ rfl)
  intro p hp
  exact ((mem_verticalBand_iff i dir p).mp hp).2

theorem drawnBand_base (i : Fin n) (dir e : Base) :
    (I.drawnBand i dir).base e = standardInterval i e.coordinate := by
  calc
    _ = I.endpoint '' (verticalBand i dir).base e := (SmoothPatch.image_base_of_endpoint (I := I)
      (Q := (I.drawnBand i dir).toSmoothPatch) (P := (verticalBand i dir).toSmoothPatch) (fun _ _ ↦ rfl) e).symm
    _ = _ := by
      rw [verticalBand_base]
      apply EqOn.image_eq_self
      intro p hp
      apply I.fixed 1 ⟨zero_le_one,le_rfl⟩
      cases e
      · exact Or.inl hp.2.2
      · exact Or.inr hp.2.2

theorem drawnBand_disjoint (dir : Fin n → Base) : Pairwise (fun i j ↦
    Disjoint (I.drawnBand i (dir i)).support (I.drawnBand j (dir j)).support) := by
  intro i j hij
  rw [drawnBand_support,drawnBand_support,disjoint_left]
  rintro p ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hs : y = x := I.leftInvOn_endpoint.injOn ((mem_verticalBand_iff ..).1 hy).2
    ((mem_verticalBand_iff ..).1 hx).2 he
  exact disjoint_left.mp ((verticalSurface dir).disjoint_bands hij) hx (hs ▸ hy)

def drawnPieces (dir : Fin n → Base) : RibbonPieces :=
  { verticalPieces dir with band := fun i ↦ I.drawnBand i (dir i) }

theorem drawnPieces_support (dir : Fin n → Base) :
    (I.drawnPieces dir).support = I.endpoint '' (verticalPieces dir).support := by
  simp only [RibbonPieces.support,drawnPieces,verticalPieces,iUnion_of_empty,union_empty,image_iUnion,drawnBand_support]

theorem endpoint_depth_function : ContDiff ℝ ∞ (fun p ↦ (I.symm.endpoint p).2.1) :=
  contDiff_fst.comp (contDiff_snd.comp (I.symm.smooth.comp (contDiff_const.prodMk contDiff_id)))

theorem endpoint_depth_regular {p : Space} (hp : p ∈ slab) :
    fderiv ℝ (fun q ↦ (I.symm.endpoint q).2.1) p ≠ 0 := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd : fderiv ℝ (fun q ↦ (I.symm.endpoint q).2.1) p = L.comp (fderiv ℝ I.symm.endpoint p) :=
    (L.hasFDerivAt.comp p (I.symm.differentiable_endpoint p).hasFDerivAt).fderiv
  obtain ⟨w,hw⟩ := I.symm.fderiv_endpoint_surjective hp (0,1,0)
  intro he
  have h := DFunLike.congr_fun (hd.symm.trans he) w
  rw [ContinuousLinearMap.comp_apply,hw] at h
  exact one_ne_zero h

/-- The normal of the planar band transported by the ambient differential. -/
def drawnNormal (p : Space) : Space := fderiv ℝ I.endpoint (I.symm.endpoint p) (0,-1,0)

theorem continuous_drawnNormal : Continuous I.drawnNormal := by
  have hf : ContDiff ℝ ∞ I.endpoint := I.smooth.comp (contDiff_const.prodMk contDiff_id)
  exact ((hf.continuous_fderiv (by simp)).comp I.symm.differentiable_endpoint.continuous).clm_apply continuous_const

theorem drawnBand_positive (i : Fin n) (dir : Base) :
    (I.drawnBand i dir).positivelyOriented I.drawnNormal := by
  intro p hp
  let x := rectangleParam i p
  have hs : x ∈ slab := rectangle_mem_slab i hp
  have hx : (x,(0,-1,0)) ∈ (verticalBand i dir).orientedSupport := by
    refine ⟨p,hp,rfl,?_⟩
    change 0 < orientedVolume (fderiv ℝ (rectangleParam i) p _) (fderiv ℝ (rectangleParam i) p _) _
    rw [rectangleParam_fderiv]
    norm_num [orientedVolume,verticalLinear]
  have hh : I.tangentEndpoint (x,(0,-1,0)) ∈ (I.drawnBand i dir).orientedSupport := by
    rw [I.drawnBand_orientedSupport]; exact mem_image_of_mem _ hx
  obtain ⟨q,hq,he,hvol⟩ := hh
  have he' : q = p := (I.drawnBand i dir).embedding hq hp he
  subst q
  change 0 < orientedVolume _ _ (fderiv ℝ I.endpoint (I.symm.endpoint (I.endpoint x)) _)
  rw [I.leftInvOn_endpoint hs]
  exact hvol

end

end Turaev94.RibbonGraphs.AmbientIsotopy
