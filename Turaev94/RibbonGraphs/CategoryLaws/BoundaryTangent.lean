/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.BoundaryCoordinates
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Tangent maps under flat collar conjugation

Off the boundary the tangent map is the ordinary chain rule for the two
changes of height. On the plane the smooth extension from the stationary
exterior half-space has the identity derivative.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter
open scoped Topology ContDiff

/-- The point and differential of an ambient map act on transverse vectors. -/
noncomputable def mapPointTangent (f : Space → Space) (x : Space × Space) : Space × Space :=
  (f x.1,fderiv ℝ f x.1 x.2)

theorem Base.mapInward_height (e : Base) (f : ℝ → ℝ) (p : Space) :
    e.inwardHeight (e.mapInward f p).2.2 = f (e.inwardHeight p.2.2) := e.inwardHeight_involutive _

theorem Base.mapInward_slab (e : Base) {f : ℝ → ℝ} (h : MapsTo f (Icc 0 1) (Icc 0 1)) :
    MapsTo (e.mapInward f) slab slab := by
  intro p hp
  apply (e.inwardHeight_mem _).mp
  rw [e.mapInward_height]
  exact h ((e.inwardHeight_mem _).mpr hp)

theorem Base.differentiableAt_mapInward (e : Base) (f : ℝ → ℝ) (p : Space)
    (h : DifferentiableAt ℝ f (e.inwardHeight p.2.2)) : DifferentiableAt ℝ (e.mapInward f) p := by
  have di : Differentiable ℝ e.inwardHeight := by cases e <;> unfold Base.inwardHeight <;> fun_prop
  exact differentiableAt_fst.prodMk (differentiableAt_snd.fst.prodMk
    ((di _).comp p (h.comp p ((di _).comp p differentiableAt_snd.snd))))

theorem Base.mapInward_depth (e : Base) (f : ℝ → ℝ) (p v : Space)
    (h : DifferentiableAt ℝ f (e.inwardHeight p.2.2)) :
    (fderiv ℝ (e.mapInward f) p v).2.1 = v.2.1 := by
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have eq : y ∘ e.mapInward f = y := rfl
  have he := congrArg (fun g : Space → ℝ ↦ fderiv ℝ g p) eq
  simp only [fderiv_comp p y.differentiableAt (e.differentiableAt_mapInward f p h),y.fderiv] at he
  exact DFunLike.congr_fun he v

theorem AmbientIsotopy.inward_pos (I : AmbientIsotopy) (e : Base) {p : Space} (hp : p ∈ slab)
    (h : 0 < e.inwardHeight p.2.2) : 0 < e.inwardHeight (I.endpoint p).2.2 := by
  have tm : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have nonneg := ((e.inwardHeight_mem _).mpr (I.maps_slab _ tm hp)).1
  refine lt_of_le_of_ne nonneg fun eq ↦ ?_
  have plane : (I.endpoint p).2.2 = 0 ∨ (I.endpoint p).2.2 = 1 := by
    cases e with
    | bottom => exact .inl eq.symm
    | top => exact .inr (by change 0=1-_ at eq; linarith)
  have fixed := (I.symm.fixed _ tm _ plane).symm.trans (I.leftInvOn_endpoint hp)
  rw [fixed] at eq
  exact h.ne eq

private theorem unique_slab : UniqueDiffOn ℝ slab := by
  have eq : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc 0 1) := by ext p; simp [slab]
  rw [eq]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)

/-- At positive inward distance, conjugation acts on a point and vector by the three tangent maps. -/
theorem AmbientIsotopy.flatAt_tangent_inward (I : AmbientIsotopy) (e : Base) {d : ℝ}
    (hd : 0 < d) (d1 : d < 1) (p v : Space) (hp : p ∈ slab) (h : 0 < e.inwardHeight p.2.2) :
    (I.flatAt e hd d1).tangentEndpoint (p,v) = mapPointTangent (e.mapInward (collarUp hd))
      (I.tangentEndpoint (mapPointTangent (e.mapInward (collarDown d)) (p,v))) := by
  let D := e.mapInward (collarDown d)
  let U := e.mapInward (collarUp hd)
  have ds : D p ∈ slab := e.mapInward_slab (fun _ hz ↦ collarDown_mem hd d1.le hz) hp
  have dp : 0 < e.inwardHeight (D p).2.2 := (e.mapInward_height ..) ▸ collarDown_pos hd h
  have dD := e.differentiableAt_mapInward (collarDown d) p ((smooth_collarDown d).differentiable (by decide) _)
  have dU := e.differentiableAt_mapInward (collarUp hd) (I.endpoint (D p))
    ((contDiffAt_collarUp hd (I.inward_pos e ds dp)).differentiableAt (by decide))
  have eq : EqOn (I.flatAt e hd d1).endpoint (U ∘ I.endpoint ∘ D) slab := I.flatAt_endpoint e hd d1
  have deriv := fderivWithin_congr' (𝕜 := ℝ) eq hp
  have dID : DifferentiableAt ℝ (I.endpoint ∘ D) p := (I.differentiable_endpoint _).comp p dD
  rw [fderivWithin_eq_fderiv (unique_slab _ hp) ((I.flatAt e hd d1).differentiable_endpoint _),
    fderivWithin_eq_fderiv (unique_slab _ hp) (dU.comp p dID),
    fderiv_comp p dU dID,fderiv_comp p (I.differentiable_endpoint _) dD] at deriv
  exact Prod.ext (eq hp) (DFunLike.congr_fun deriv v)

/-- At the boundary the entire first derivative is the identity. -/
theorem AmbientIsotopy.flatAt_tangent_plane (I : AmbientIsotopy) (e : Base) {d : ℝ}
    (hd : 0 < d) (d1 : d < 1) (p v : Space) (h : e.inwardHeight p.2.2 = 0) :
    (I.flatAt e hd d1).tangentEndpoint (p,v) = (p,v) := by
  let E := {q : Space | e.inwardHeight q.2.2 ≤ 0}
  have unique : UniqueDiffOn ℝ E := by
    cases e with
    | bottom =>
      have eq : E = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Iic 0) := by ext q; simp [E,Base.inwardHeight]
      rw [eq]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Iic _))
    | top =>
      have eq : E = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici 1) := by ext q; simp [E,Base.inwardHeight]
      rw [eq]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _))
  have eq : EqOn (I.flatAt e hd d1).endpoint id E := fun q hq ↦ (I.flatAt_exterior e hd d1 1 q hq).1
  have hp : p ∈ E := h.le
  have dt := fderivWithin_congr' (𝕜 := ℝ) eq hp
  rw [fderivWithin_eq_fderiv (unique _ hp) ((I.flatAt e hd d1).differentiable_endpoint _),
    fderivWithin_eq_fderiv (unique _ hp) differentiableAt_id,fderiv_id] at dt
  exact Prod.ext (eq hp) (DFunLike.congr_fun dt v)

end Turaev94.RibbonGraphs

