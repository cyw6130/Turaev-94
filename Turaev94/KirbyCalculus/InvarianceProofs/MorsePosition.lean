/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.CompressedPair
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Morse heights for all surgery components

Tilt the picture height by a common multiple of its horizontal coordinate.
At a degenerate critical point this coefficient is a critical value of the
negative ratio of the height and horizontal velocities. Sard's theorem in
one dimension allows an arbitrarily small simultaneous choice.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set MeasureTheory Filter
open scoped ContDiff

private theorem ae_regular_value (f : ℝ → ℝ) :
    ∀ᵐ a : ℝ, ∀ t, HasDerivAt f 0 t → f t ≠ a := by
  let S := {t : ℝ | HasDerivAt f 0 t}
  have null : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ ↦ 0)
    · intro t ht
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using
        (show HasDerivAt f 0 t from ht).hasFDerivAt.hasFDerivWithinAt (s := S)
    · intro _ _
      simp
  filter_upwards [compl_mem_ae_iff.mpr null] with a ha t ht he
  exact ha ⟨t,ht,he⟩

private theorem ae_morse_tilt (x z : ℝ → ℝ) (hx : ContDiff ℝ ∞ x) (hz : ContDiff ℝ ∞ z)
    (regular : ∀ t, deriv x t = 0 → deriv z t ≠ 0) :
    ∀ᵐ a : ℝ, ∀ t, let h := fun v ↦ z v + a * x v
      deriv h t = 0 → deriv (deriv h) t ≠ 0 := by
  let slope t := -deriv z t / deriv x t
  have dx := (contDiff_infty_iff_deriv.mp hx).2.differentiable (by decide)
  have dz := (contDiff_infty_iff_deriv.mp hz).2.differentiable (by decide)
  filter_upwards [ae_regular_value slope] with a good t
  let h v := z v + a * x v
  have first : deriv h = fun v ↦ deriv z v + a * deriv x v := funext fun v ↦
    (((hz.differentiable (by decide) v).hasDerivAt).add
      ((hx.differentiable (by decide) v).hasDerivAt.const_mul a)).deriv
  change deriv h t = 0 → deriv (deriv h) t ≠ 0
  have second : deriv (fun v ↦ deriv z v + a * deriv x v) t =
      deriv (deriv z) t + a * deriv (deriv x) t :=
    ((dz t).hasDerivAt.add ((dx t).hasDerivAt.const_mul a)).deriv
  rw [first,second]
  intro crit degen
  have hn : deriv x t ≠ 0 := by
    intro zero
    exact regular t zero (by simpa only [zero,mul_zero,add_zero] using crit)
  have val : slope t = a := (div_eq_iff hn).2 (by linarith)
  have differential := (dz t).hasDerivAt.neg.div (dx t).hasDerivAt hn
  have num : -(deriv (deriv z) t) * deriv x t - (-deriv z t) * deriv (deriv x) t = 0 := by
    rw [show -deriv (deriv z) t = a * deriv (deriv x) t by linarith,
      show -deriv z t = a * deriv x t by linarith]
    ring
  exact good t (by simpa only [Pi.neg_apply,num,zero_div,slope,Pi.div_def,Pi.neg_def] using differential) val

namespace FramedLinkDiagram

variable {m : ℕ} (L : FramedLinkDiagram m)

private theorem ae_morse_components :
    ∀ᵐ a : ℝ, ∀ i t, let h := fun v ↦ (L.plane i v).im + a * (L.plane i v).re
      deriv h t = 0 → deriv (deriv h) t ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  apply ae_morse_tilt _ _ (Complex.reCLM.contDiff.comp (L.smooth_plane i))
    (Complex.imCLM.contDiff.comp (L.smooth_plane i))
  intro t rx rz
  have v := ((L.smooth_plane i).differentiable (by decide) t).hasDerivAt
  exact L.regular i t (Complex.ext
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t v).deriv.symm.trans rx)
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t v).deriv.symm.trans rz))

end FramedLinkDiagram

/-- An arbitrarily small tilt followed by vertical compression gives Morse height on
every surgery component while transporting the entire parametrized colored graph. -/
theorem SurgeryPair.exists_morse_pair_in_middle_slab {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (slope : ℝ) (k : ℝ) (hk : 0 < k) (Q : SurgeryPair C m),
      |slope| < ε ∧ Q.link = P.link.rescaleHeight hk (1/2) slope ∧
      Nonempty (ColoredReplacement
        (fun p q ↦ q = (SpaceIsotopy.verticalAffine hk (1/2) slope).forward (1,p)) P.graph Q.graph) ∧
      (∀ p ∈ range Q.link.lifted ∪ Q.graph.surface.support, p.2.2 ∈ Ioo (1/4 : ℝ) (3/4)) ∧
      ∀ i t, let h := fun u ↦ (Q.link.curve i u).2.2
        deriv h t = 0 → deriv (deriv h) t ≠ 0 := by
  obtain ⟨a,ha,morse⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure ℝ) 0 hε).ne'
    (ae_restrict_of_ae P.link.ae_morse_components)
  obtain ⟨k,hk,Q,link,tr,inside⟩ := P.exists_pair_in_middle_slab a
  refine ⟨a,k,hk,Q,by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ha,
    link,tr,inside,?_⟩
  intro i t
  let h (v : ℝ) := (P.link.plane i v).im + a * (P.link.plane i v).re
  have sm : ContDiff ℝ ∞ h := (Complex.imCLM.contDiff.comp (P.link.smooth_plane i)).add
    (contDiff_const.mul (Complex.reCLM.contDiff.comp (P.link.smooth_plane i)))
  have eq : (fun u ↦ (Q.link.curve i u).2.2) = fun u ↦ k * h u + 1/2 := by rw [link]; rfl
  have D : deriv (fun u ↦ k * h u + 1/2) = fun u ↦ k * deriv h u := funext fun u ↦
    (((sm.differentiable (by decide) u).hasDerivAt.const_mul k).add_const _).deriv
  dsimp only
  rw [eq,D,(((contDiff_infty_iff_deriv.mp sm).2.differentiable (by decide) t).hasDerivAt.const_mul k).deriv]
  exact fun crit ↦ mul_ne_zero hk.ne' (morse i t ((mul_eq_zero.mp crit).resolve_left hk.ne'))

end Turaev94.KirbyCalculus
