/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryFibers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# One-sided branches through free ends

Height is a smooth local coordinate at each free end. Its inverse stays in the
band parameter interval on the slab side of the boundary. Continuation along
that branch preserves the signed color prescribed at the port.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Filter Set CategoryTheory
open scoped Topology

private theorem eventually_mem_parameter_interval {f : ℝ → ℝ} {d : ℝ} (side e : Base)
    (hd : HasDerivAt f d side.coordinate) (hne : d ≠ 0) (hs : 0 < d ↔ e = side)
    (hf : f side.coordinate = e.coordinate) :
    ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] side.coordinate, f w ∈ Icc 0 1 := by
  have slope_sign : ∀ᶠ w in 𝓝[≠] side.coordinate,
      (0 < slope f side.coordinate w ↔ e = side) ∧ slope f side.coordinate w ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hd.tendsto_slope.eventually (gt_mem_nhds h)] with w hw
      exact ⟨iff_of_false (not_lt_of_ge hw.le) (fun he ↦ h.not_gt (hs.mpr he)),hw.ne⟩
    · filter_upwards [hd.tendsto_slope.eventually (lt_mem_nhds h)] with w hw
      exact ⟨iff_of_true hw (hs.mp h),hw.ne'⟩
  have bound : ∀ᶠ w in 𝓝 side.coordinate,
      e.coordinate - 1 < f w ∧ f w < e.coordinate + 1 :=
    (continuousAt_const.eventually_lt hd.continuousAt (by rw [hf]; linarith)).and
      (hd.continuousAt.eventually_lt continuousAt_const (by rw [hf]; linarith))
  filter_upwards [(eventually_nhdsWithin_iff.mp slope_sign).filter_mono nhdsWithin_le_nhds,
    bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w sign hb hw
  by_cases he : w = side.coordinate
  · rw [he, hf]
    cases e <;> norm_num [Base.coordinate]
  have h := sign he
  rw [slope_def_field, hf] at h
  cases side <;> cases e <;>
    norm_num [Base.coordinate, mem_Icc, div_pos_iff, div_ne_zero_iff] at h hb he hw ⊢ <;>
    grind

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- A height inverse through a free port, with its one-sided parameter bound. -/
theorem exists_freeCorePoint_height_inverse (side : Base) (i : Fin (side.select k l)) :
    let p := G.freeCorePoint side i
    let z := side.coordinate
    let h := G.heightFunction p.1
    ∃ f : ℝ → ℝ, ContinuousAt f z ∧ f z = p.2.val ∧
      (∀ᶠ u in 𝓝 p.2.val, f (h u) = u) ∧
      (∀ᶠ w in 𝓝 z, h (f w) = w) ∧ ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] z, f w ∈ Icc 0 1 := by
  let p := G.freeCorePoint side i
  let e := (G.ends.symm (G.freePort side i)).2
  let h := G.heightFunction p.1
  have hz : h e.coordinate = side.coordinate := (G.freeCorePoint_mem_standardInterval side i).2.2
  have dh : HasStrictDerivAt h (deriv h e.coordinate) e.coordinate :=
    (G.contDiff_projectedCore p.1).snd.hasStrictDerivAt (by decide)
  have reg := G.freeCorePoint_tangent side i
  change (G.tangent p).2 ≠ 0 ∧ (0 < (G.tangent p).2 ↔ e = side) at reg
  rw [← G.deriv_heightFunction] at reg
  let f := dh.localInverse _ _ _ reg.1
  have df : HasDerivAt f (deriv h e.coordinate)⁻¹ side.coordinate :=
    hz ▸ (dh.to_localInverse reg.1).hasDerivAt
  have left := dh.eventually_left_inverse reg.1
  have fz : f side.coordinate = e.coordinate := hz ▸ left.self_of_nhds
  exact ⟨f,df.continuousAt,fz,left,hz ▸ dh.eventually_right_inverse reg.1,
    eventually_mem_parameter_interval side e df (inv_ne_zero reg.1)
      (inv_pos.trans reg.2) fz⟩

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- The tangent sign at a free end agrees with the incidence convention of the coloring. -/
theorem regularColor_freeCorePoint (side : Base) (i : Fin (side.select s.length t.length)) :
    regularColor G (G.surface.freeCorePoint side i) (G.surface.freeCorePoint_tangent side i).1 =
      G.surface.signedColor G.bandColor (G.surface.freePort side i) := by
  have ⟨hr,hs⟩ := G.surface.freeCorePoint_tangent side i
  unfold regularColor RibbonSurface.signedColor
  unfold RibbonSurface.freeCorePoint at *
  generalize G.surface.ends.symm (G.surface.freePort side i) = a at *
  obtain ⟨b,e⟩ := a
  let v := (G.surface.tangent (G.surface.endCorePoint (b,e))).2
  change 0 < v ↔ e = side at hs
  change v ≠ 0 at hr
  change (if 0 < G.surface.direction (.inl b) * v then SignedColor.up (G.bandColor b)
    else .down (G.bandColor b)) = _
  rcases lt_or_gt_of_ne hr with hn | hp <;>
    cases side <;> cases e <;> cases hb : (G.surface.band b).start <;>
    simp_all [RibbonSurface.direction, RibbonSurface.freePort] <;> linarith

end StandardProjection

end Turaev94.RibbonGraphs
