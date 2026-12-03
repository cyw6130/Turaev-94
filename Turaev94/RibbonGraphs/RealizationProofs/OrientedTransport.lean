/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Orientation
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Differential transport of the full oriented support

A change of ambient coordinates whose differential is onto and has positive determinant
carries both the sheet and its positive transverse half-spaces. The parametrizations need
only agree on the closed square. This works at its edges, including bases on the fixed planes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

/-- The differential sends a point and transverse vector to the corresponding tangent data. -/
noncomputable def tangentMap (f : Space → Space) (x : Space × Space) : Space × Space :=
  (f x.1, fderiv ℝ f x.1 x.2)

theorem SmoothPatch.image_orientedSupport {P Q : SmoothPatch} {f : Space → Space}
    (hf : Differentiable ℝ f) (he : EqOn (f ∘ P.param) Q.param unitSquare)
    (hpos : ∀ x ∈ P.support, 0 < spaceDet (fderiv ℝ f x))
    (hsurj : ∀ x ∈ P.support, Function.Surjective (fderiv ℝ f x)) :
    tangentMap f '' P.orientedSupport = Q.orientedSupport := by
  have hd {p} (hp : p ∈ unitSquare) :
      fderiv ℝ Q.param p = (fderiv ℝ f (P.param p)).comp (fderiv ℝ P.param p) := by
    have hu : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
    have h := fderivWithin_congr' (𝕜 := ℝ) he hp
    have hP := P.smooth.differentiable (by simp)
    rw [fderivWithin_eq_fderiv (hu _ hp) ((hf.comp hP) p), fderivWithin_eq_fderiv (hu _ hp)
      (Q.smooth.differentiable (by simp) p), fderiv_comp p (hf _) (hP p)] at h
    exact h.symm
  ext x
  constructor
  · rintro ⟨⟨q,w⟩,⟨p,hp,rfl,hw⟩,rfl⟩
    refine ⟨p,hp,(he hp).symm,?_⟩
    change 0 < orientedVolume _ _ (fderiv ℝ f (P.param p) w)
    rw [hd hp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,orientedVolume_map]
    exact mul_pos (hpos _ ⟨p,hp,rfl⟩) hw
  · rintro ⟨p,hp,hq,hw⟩
    obtain ⟨w,heq⟩ := hsurj _ ⟨p,hp,rfl⟩ x.2
    refine ⟨(P.param p,w),⟨p,hp,rfl,?_⟩,Prod.ext ((he hp).trans hq) heq⟩
    rw [hd hp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← heq,orientedVolume_map] at hw
    exact (mul_pos_iff_of_pos_left (hpos _ ⟨p,hp,rfl⟩)).mp hw

theorem AmbientIsotopy.fderiv_endpoint_surjective (I : AmbientIsotopy) {p : Space} (hp : p ∈ slab) :
    Function.Surjective (fderiv ℝ I.endpoint p) := by
  intro w
  have he : I.endpoint p ∈ slab := I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ hp
  have h := I.symm.leftInvOn_tangentEndpoint (x := (I.endpoint p,w)) he
  have h' := congrArg Prod.snd h
  change fderiv ℝ I.endpoint (I.symm.endpoint (I.endpoint p)) (fderiv ℝ I.symm.endpoint (I.endpoint p) w) = w at h'
  rw [I.leftInvOn_endpoint hp] at h'
  exact ⟨_,h'⟩

/-- A smooth relative ambient isotopy carries the entire oriented support when it agrees
with the destination parametrization on the square. -/
theorem AmbientIsotopy.image_orientedSupport {P Q : SmoothPatch} (I : AmbientIsotopy)
    (hs : P.support ⊆ slab) (he : EqOn (I.endpoint ∘ P.param) Q.param unitSquare) :
    I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport :=
  SmoothPatch.image_orientedSupport I.differentiable_endpoint he
    (fun _ hp ↦ I.spaceDet_endpoint_pos (hs hp)) (fun _ hp ↦ I.fderiv_endpoint_surjective (hs hp))

/-- The same pointwise chart equality carries each distinguished base. -/
theorem SmoothPatch.image_base_of_endpoint {I : AmbientIsotopy} {P Q : SmoothPatch}
    (he : EqOn (I.endpoint ∘ P.param) Q.param unitSquare)
    (e : Base) : I.endpoint '' P.base e = Q.base e := by
  rw [base, image_image, base]
  exact image_congr (fun x hx ↦ he (x := (x,e.coordinate)) ⟨hx,by cases e <;> norm_num [Base.coordinate]⟩)

end Turaev94.RibbonGraphs
