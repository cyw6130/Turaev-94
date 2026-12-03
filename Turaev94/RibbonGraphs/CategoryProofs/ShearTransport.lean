/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Shear
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Transport of oriented pieces under a change of lateral placement

Only the chart on its closed square is specified by a lateral inclusion.
Unique differentiability of the square recovers both tangent vectors there,
including at the edges and corners.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff Topology

theorem SmoothPatch.orientedSupport_eq_of_eqOn {P Q : SmoothPatch}
    (h : EqOn P.param Q.param unitSquare) : P.orientedSupport = Q.orientedSupport := by
  have hu : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hd (p : ℝ × ℝ) (hp : p ∈ unitSquare) : fderiv ℝ P.param p = fderiv ℝ Q.param p := by
    have he := fderivWithin_congr' (𝕜 := ℝ) h hp
    rwa [fderivWithin_eq_fderiv (hu p hp) (P.smooth.differentiable (by decide) p),
      fderivWithin_eq_fderiv (hu p hp) (Q.smooth.differentiable (by decide) p)] at he
  ext ⟨x,v⟩
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  rw [h hp, hd p hp]

theorem SmoothPatch.base_eq_of_eqOn {P Q : SmoothPatch}
    (h : EqOn P.param Q.param unitSquare) (e : Base) : P.base e = Q.base e :=
  image_congr fun _ hx ↦ h ⟨hx, by cases e <;> norm_num [Base.coordinate]⟩

/-- Transport an oriented transverse vector by the differential of a height-dependent shear. -/
noncomputable def lateralTangent (a : ℝ → ℝ) (x : Space × Space) : Space × Space :=
  (lateralShift a x.1, shearLinear (deriv a x.1.2.2) x.2)

theorem SmoothPatch.shear_orientedSupport (P : SmoothPatch) {a : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) : (P.shear ha).orientedSupport = lateralTangent a '' P.orientedSupport := by
  have hd (p : ℝ × ℝ) (v : ℝ × ℝ) : fderiv ℝ (P.shear ha).param p v =
      shearLinear (deriv a (P.param p).2.2) (fderiv ℝ P.param p v) := by
    change fderiv ℝ (lateralShift a ∘ P.param) p v = _
    rw [fderiv_comp p ((contDiff_lateralShift ha).differentiable (by decide) _) (P.smooth.differentiable
      (by decide) _), lateralShift_fderiv ha, ContinuousLinearMap.comp_apply]
  ext ⟨x,w⟩
  constructor
  · rintro ⟨p, hp, rfl, hv⟩
    let d := deriv a (P.param p).2.2
    have inv : shearLinear d (shearLinear (-d) w) = w := by
      rw [shearLinear_apply, shearLinear_apply]
      simp [add_assoc]
    refine ⟨(P.param p, shearLinear (-d) w), ⟨p, hp, rfl, ?_⟩, Prod.ext rfl inv⟩
    rw [← shearLinear_volume d, inv]
    rwa [hd, hd] at hv
  · rintro ⟨⟨_,v⟩, ⟨p, hp, rfl, hv⟩, h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨p, hp, rfl, by rw [hd, hd]; exact (shearLinear_volume _ _ _ _).symm ▸ hv⟩

theorem AmbientIsotopy.image_lateralShift {a b : ℝ → ℝ} {S : Set Space} (I : AmbientIsotopy)
    (h : ∀ x ∈ S, I.endpoint ∘ lateralShift a =ᶠ[𝓝 x] lateralShift b) :
    I.endpoint '' (lateralShift a '' S) = lateralShift b '' S := by
  rw [image_image]
  exact image_congr fun x hx ↦ (h x hx).eq_of_nhds

theorem AmbientIsotopy.image_lateralTangent (I : AmbientIsotopy) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (P : SmoothPatch)
    (h : ∀ x ∈ P.support, I.endpoint ∘ lateralShift a =ᶠ[𝓝 x] lateralShift b) :
    I.tangentEndpoint '' (lateralTangent a '' P.orientedSupport) =
      lateralTangent b '' P.orientedSupport := by
  rw [image_image]
  apply image_congr
  rintro ⟨_,v⟩ ⟨p, hp, rfl, _⟩
  have he := h (P.param p) ⟨p, hp, rfl⟩
  refine Prod.ext he.eq_of_nhds ?_
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (I.differentiable_endpoint _) ((contDiff_lateralShift ha).differentiable
    (by decide) _), lateralShift_fderiv ha, lateralShift_fderiv hb] at hd
  exact DFunLike.congr_fun hd v

end Turaev94.RibbonGraphs
