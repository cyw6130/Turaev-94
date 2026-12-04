/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection

/-!
# Conservation of the signed overcrossings

For two nearby drawings, splice the later planar displacement on the overpassing
region to the earlier one on the underpassing region. The transition occurs where
the two depths are close. There the planar separation is uniformly positive.
The signed Jacobian of the spliced map integrates to zero on the period square,
so the overpassing part is conserved. The intermediate drawings may be singular.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.PlanarIntersection

open Set Function MeasureTheory Filter Topology Real
open scoped ContDiff

noncomputable section

private abbrev Square := Fin 2 → ℝ
private abbrev box (a T : ℝ) := Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a + T)
private def mass (r : ℝ) (f : Square → Square) (x : Square) :=
  (fderiv ℝ f x).det * density r (f x)

private theorem integrable_mass {f : Square → Square} (hf : ContDiff ℝ ∞ f) (a T r : ℝ) :
    IntegrableOn (mass r f) (box a T) :=
  ((ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))).mul
    ((continuous_density r).comp hf.continuous)).continuousOn.integrableOn_compact isCompact_Icc

private def upperMass (r : ℝ) (p : Square → Square × ℝ) : Square → ℝ :=
  {x | 0 ≤ (p x).2}.indicator (mass r (Prod.fst ∘ p))

private theorem integrable_upperMass {p : Square → Square × ℝ} (hp : ContDiff ℝ ∞ p) (a T r : ℝ) :
    IntegrableOn (upperMass r p) (box a T) :=
  (integrable_mass (f := Prod.fst ∘ p) hp.fst a T r).indicator (isClosed_le continuous_const hp.continuous.snd).measurableSet

private theorem mass_zero {f : Square → Square} {r : ℝ} (hr : 0 < r) {x : Square}
    (hx : r ≤ ‖f x‖) : mass r f x = 0 := by
  have hd : density r (f x) = 0 := by
    by_contra h
    exact hx.not_gt (by simpa using density_support hr h)
  simp [mass,hd]

private theorem integral_upperMass_eq_of_close {a T r δ : ℝ} (hT : 0 < T) (hr : 0 < r) (small : r ≤ δ)
    {p q : Square → Square × ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (pp : ∀ i x, p (x + Pi.single i T) = p x) (pq : ∀ i x, q (x + Pi.single i T) = q x)
    (sep : ∀ x ∈ box a T, 4*δ ≤ ‖p x‖)
    (near : ∀ x ∈ box a T, dist (p x) (q x) < δ) :
    (∫ x in box a T, upperMass r p x) = ∫ x in box a T, upperMass r q x := by
  have pos : 0 < δ := hr.trans_le small
  let w x := smoothTransition (((p x).2 + δ)/(2*δ))
  have hw : ContDiff ℝ ∞ w :=
    smoothTransition.contDiff.comp ((hp.snd.add contDiff_const).div_const _)
  let g (x : Square) := (p x).1 + w x • ((q x).1 - (p x).1)
  have hg : ContDiff ℝ ∞ g := hp.fst.add (hw.smul (hq.fst.sub hp.fst))
  have per (i x) : g (x + Pi.single i T) = g x := by simp only [g,w,pp,pq]
  have ident (x) (hx : x ∈ box a T) :
      mass r g x = mass r (Prod.fst ∘ p) x - upperMass r p x + upperMass r q x := by
    have close := (max_lt_iff.mp (show max (dist (p x).1 (q x).1) (dist (p x).2 (q x).2) < δ from near x hx))
    have depth := abs_lt.mp (show |(p x).2 - (q x).2| < δ from close.2)
    by_cases upper : δ < (p x).2
    · have eq : g =ᶠ[𝓝 x] Prod.fst ∘ q := by
        filter_upwards [(isOpen_lt continuous_const hp.continuous.snd).mem_nhds upper] with y hy
        change δ < (p y).2 at hy
        have one : w y = 1 := smoothTransition.one_of_one_le
          ((one_le_div (by positivity : 0 < 2*δ)).mpr (by linarith))
        simp [g,one]
      have m : mass r g x = mass r (Prod.fst ∘ q) x := by simp only [mass,eq.fderiv_eq,eq.eq_of_nhds]
      rw [m]
      simp [upperMass,show 0 ≤ (p x).2 by linarith,show 0 ≤ (q x).2 by linarith]
    by_cases lower : (p x).2 < -δ
    · have eq : g =ᶠ[𝓝 x] Prod.fst ∘ p := by
        filter_upwards [(isOpen_lt hp.continuous.snd continuous_const).mem_nhds lower] with y hy
        change (p y).2 < -δ at hy
        have zero : w y = 0 := smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        simp [g,zero]
      have m : mass r g x = mass r (Prod.fst ∘ p) x := by simp only [mass,eq.fderiv_eq,eq.eq_of_nhds]
      rw [m]
      simp [upperMass,show ¬ 0 ≤ (p x).2 by linarith,show ¬ 0 ≤ (q x).2 by linarith]
    have far : 4*δ ≤ ‖(p x).1‖ := by
      rcases le_max_iff.mp (show 4*δ ≤ max ‖(p x).1‖ |(p x).2| from sep x hx) with h | h
      · exact h
      · have hz : |(p x).2| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
        linarith
    have jump : ‖(q x).1 - (p x).1‖ < δ := by simpa [← dist_eq_norm,dist_comm] using close.1
    have offset : ‖w x • ((q x).1 - (p x).1)‖ ≤ δ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)).trans jump.le
    have m₀ := mass_zero (f := Prod.fst ∘ p) hr (x := x) (show r ≤ ‖(p x).1‖ by linarith)
    have m₁ := mass_zero (f := Prod.fst ∘ q) hr (x := x) (show r ≤ ‖(q x).1‖ by
      linarith [norm_sub_norm_le (p x).1 (q x).1, norm_sub_rev (p x).1 (q x).1])
    have mg := mass_zero (f := g) hr (x := x) (show r ≤ ‖g x‖ by
      have e := norm_sub_le (g x) (w x • ((q x).1 - (p x).1))
      rw [show g x - w x • ((q x).1 - (p x).1) = (p x).1 from add_sub_cancel_right ..] at e
      linarith)
    simp [mg,m₀,upperMass,Set.indicator_apply,m₁]
  have h := setIntegral_congr_fun (μ := volume) measurableSet_Icc ident
  change (∫ x in box a T, mass r g x) = ∫ x in box a T,
    ((mass r (Prod.fst ∘ p) - upperMass r p) x) + upperMass r q x at h
  rw [integral_add ((integrable_mass (f := Prod.fst ∘ p) hp.fst a T r).sub (integrable_upperMass hp a T r))
    (integrable_upperMass hq a T r),integral_sub' (integrable_mass (f := Prod.fst ∘ p) hp.fst a T r) (integrable_upperMass hp a T r)] at h
  have zero := integral_jacobian_density g hg a T r hT per
  have before := integral_jacobian_density (Prod.fst ∘ p) hp.fst a T r hT
    (fun i x ↦ congrArg Prod.fst (pp i x))
  change (∫ x in box a T, mass r g x) = 0 at zero
  change (∫ x in box a T, mass r (Prod.fst ∘ p) x) = 0 at before
  linarith

private theorem exists_radius_integral_upperMass_eq (a T : ℝ) (hT : 0 < T)
    (H : ℝ × Square → Square × ℝ) (cont : Continuous H)
    (smooth : ∀ t, ContDiff ℝ ∞ (fun x ↦ H (t,x)))
    (periodic : ∀ t i x, H (t,x + Pi.single i T) = H (t,x))
    (apart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ box a T, H (t,x) ≠ 0) :
    ∃ δ > 0, ∀ r, 0 < r → r ≤ δ →
      (∫ x in box a T, upperMass r (fun y ↦ H (0,y)) x) = ∫ x in box a T, upperMass r (fun y ↦ H (1,y)) x := by
  let K := Icc (0:ℝ) 1 ×ˢ box a T
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε,hε,bound⟩ := compact.exists_forall_le' cont.norm.continuousOn
    (fun z hz ↦ norm_pos_iff.mpr (apart _ hz.1 _ hz.2))
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η,hη,step⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) δ hδ
  refine ⟨δ,hδ,fun r hr small ↦ ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η)
  have pos : (0 : ℝ) < N := (one_div_pos.mpr hη).trans hN
  let t (k : ℕ) := (k : ℝ)/N
  have time (k : ℕ) (hk : k ≤ N) : t k ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) pos.le,(div_le_one pos).mpr (by exact_mod_cast hk)⟩
  have travel (k : ℕ) : dist (t k) (t (k+1)) < η := by
    rw [dist_comm,Real.dist_eq,show t (k+1)-t k = 1/N by simp [t,add_div], abs_of_pos (one_div_pos.mpr pos)]
    exact (div_lt_iff₀ pos).mpr (by simpa only [mul_comm] using (div_lt_iff₀ hη).mp hN)
  let value s := ∫ x in box a T, upperMass r (fun y ↦ H (s,y)) x
  have reach (k : ℕ) (hk : k ≤ N) : value 0 = value (t k) := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      apply (ih hk').trans
      apply integral_upperMass_eq_of_close hT hr small (smooth _) (smooth _) (periodic _) (periodic _)
      · intro x hx
        have b := bound (t k,x) ⟨time k hk',hx⟩
        dsimp [δ]
        linarith
      · intro x hx
        exact step _ ⟨time k hk',hx⟩ _ ⟨time (k+1) hk,hx⟩ (by simpa [Prod.dist_eq] using travel k)
  simpa only [t,div_self pos.ne'] using reach N le_rfl

private theorem exists_radius_upperMass (a T : ℝ) (p : Square → Square × ℝ)
    (hp : ContDiff ℝ ∞ p) (S : Finset Square)
    (roots : ∀ x, x ∈ S ↔ x ∈ box a T ∧ 0 ≤ (p x).2 ∧ (p x).1 = 0)
    (regular : ∀ x ∈ S, x ∈ interior (box a T) ∧ 0 < (p x).2 ∧ (fderiv ℝ (Prod.fst ∘ p) x).det ≠ 0) :
    ∃ ε > 0, ∀ r, 0 < r → r ≤ ε → (∫ x in box a T, upperMass r p x) =
      (∑ x ∈ S, if 0 < (fderiv ℝ (Prod.fst ∘ p) x).det then (1 : ℝ) else -1) * ∫ y, density r y := by
  let K := box a T ∩ {x | 0 ≤ (p x).2}
  have closed : IsClosed {x | 0 ≤ (p x).2} := isClosed_le continuous_const hp.continuous.snd
  have comp : IsCompact K := isCompact_Icc.inter_right closed
  obtain ⟨V,hV,localize⟩ := exists_nhds_signed_crossing_integral (Prod.fst ∘ p) hp.fst comp S
    (fun x ↦ (roots x).trans and_assoc.symm) (fun x hx ↦ ⟨by
      rw [interior_inter]
      exact ⟨(regular x hx).1,mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset ((isOpen_lt continuous_const hp.continuous.snd).mem_nhds (regular x hx).2.1) (fun _ (h : 0 < _) ↦ h.le))⟩,
      (regular x hx).2.2⟩)
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε,hε,fun r hr small ↦ ?_⟩
  rw [upperMass,setIntegral_indicator closed.measurableSet]
  exact localize _ (continuous_density r) ((density_support hr).trans ((Metric.ball_subset_ball small).trans ball))

/-- Signed regular overcrossing counts agree at the two ends of a disjoint
homotopy. The plane coordinates give the projected displacement and the last
coordinate distinguishes which branch passes above the other. -/
theorem sum_sign_det_eq_of_homotopy (a T : ℝ) (hT : 0 < T)
    (H : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ) (cont : Continuous H)
    (smooth : ∀ t, ContDiff ℝ ∞ (fun x ↦ H (t,x)))
    (periodic : ∀ t i x, H (t,x + Pi.single i T) = H (t,x))
    (apart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a+T), H (t,x) ≠ 0)
    (S₀ S₁ : Finset (Fin 2 → ℝ))
    (roots₀ : ∀ x, x ∈ S₀ ↔ x ∈ Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a+T) ∧ 0 ≤ (H (0,x)).2 ∧ (H (0,x)).1 = 0)
    (roots₁ : ∀ x, x ∈ S₁ ↔ x ∈ Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a+T) ∧ 0 ≤ (H (1,x)).2 ∧ (H (1,x)).1 = 0)
    (regular₀ : ∀ x ∈ S₀, x ∈ interior (Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a+T)) ∧ 0 < (H (0,x)).2 ∧
      (fderiv ℝ (fun y ↦ (H (0,y)).1) x).det ≠ 0)
    (regular₁ : ∀ x ∈ S₁, x ∈ interior (Icc (fun _ : Fin 2 ↦ a) (fun _ ↦ a+T)) ∧ 0 < (H (1,x)).2 ∧
      (fderiv ℝ (fun y ↦ (H (1,y)).1) x).det ≠ 0) :
    (∑ x ∈ S₀, if 0 < (fderiv ℝ (fun y ↦ (H (0,y)).1) x).det then (1 : ℤ) else -1) =
      ∑ x ∈ S₁, if 0 < (fderiv ℝ (fun y ↦ (H (1,y)).1) x).det then 1 else -1 := by
  obtain ⟨δ,hδ,e⟩ := exists_radius_integral_upperMass_eq a T hT H cont smooth periodic apart
  obtain ⟨δ₀,h₀,e₀⟩ := exists_radius_upperMass a T _ (smooth 0) S₀ roots₀ regular₀
  obtain ⟨δ₁,h₁,e₁⟩ := exists_radius_upperMass a T _ (smooth 1) S₁ roots₁ regular₁
  let r := min δ (min δ₀ δ₁)
  have hr : 0 < r := lt_min hδ (lt_min h₀ h₁)
  have count := e r hr (min_le_left ..)
  rw [e₀ r hr ((min_le_right ..).trans (min_le_left ..)),
      e₁ r hr ((min_le_right ..).trans (min_le_right ..))] at count
  exact_mod_cast mul_right_cancel₀ (integral_density_pos hr).ne' count

end
end Turaev94.KirbyCalculus.PlanarIntersection
