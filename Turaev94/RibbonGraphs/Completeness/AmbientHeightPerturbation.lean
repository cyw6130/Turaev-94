/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.MorseDegeneracies
public import Turaev94.RibbonGraphs.ProjectionProofs.HeightIsotopy
public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Ambient realization of a height perturbation on an interior time interval

On a core chart parametrized by the picture abscissa, the quadratic perturbation
of logarithmic height is induced by an explicit diffeomorphism of the slab.
A time cutoff gives identical endpoint maps on the entire ambient space, so
composing with the perturbation retains every colored endpoint matching.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightTilt

open Set CategoryTheory AmbientIsotopy LateralPlacement Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

/-- Smooth extension of a height translation which is the identity on all
ambient heights at translation parameter zero. -/
def shift (u z : ℝ) : ℝ := z + (height u z - height 0 z)

theorem shift_zero (z : ℝ) : shift 0 z = z := by simp only [shift, sub_self, add_zero]

theorem shift_eq_height (u : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) : shift u z = height u z := by
  rw [shift, zero_height hz, add_sub_cancel]

private theorem contDiff_shift : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ shift p.1 p.2) :=
  contDiff_snd.add (contDiff_height.sub
    (contDiff_height.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd)))

/-- Move only the height, using the current time and abscissa to choose the translation. -/
def moveBy (f : ℝ × ℝ → ℝ) (q : ℝ × Space) : Space :=
  (q.2.1, q.2.2.1, shift (f (q.1, q.2.1)) q.2.2.2)

theorem contDiff_moveBy {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (moveBy f) :=
  contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (contDiff_shift.comp ((hf.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
      contDiff_snd.snd.snd)))

theorem shift_inv (u : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    shift (-u) (shift u z) = z := by
  rw [shift_eq_height _ hz, shift_eq_height _ (height_mem _ hz), height_add _ _ hz,
    neg_add_cancel, zero_height hz]

/-- Apply a smooth time- and abscissa-dependent translation to the logarithmic height. -/
def abscissaIsotopy (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (h₀ : ∀ x, f (0, x) = 0) :
    AmbientIsotopy where
  forward := moveBy f
  backward := moveBy (-f)
  smooth := contDiff_moveBy hf
  smooth_inv := contDiff_moveBy hf.neg
  maps_slab t _ p hp := by
    change shift _ _ ∈ Icc 0 1
    rw [shift_eq_height _ hp]
    exact height_mem _ hp
  inv_maps_slab t _ p hp := by
    change shift _ _ ∈ Icc 0 1
    rw [shift_eq_height _ hp]
    exact height_mem _ hp
  left_inv t _ p hp := Prod.ext rfl (Prod.ext rfl (shift_inv _ hp))
  right_inv t _ p hp := Prod.ext rfl (Prod.ext rfl (by simpa only [moveBy, Pi.neg_apply, neg_neg] using shift_inv (-f (t,p.1)) hp))
  start p _ := Prod.ext rfl (Prod.ext rfl (by simp only [moveBy, h₀, shift_zero]))
  fixed t _ p hp := Prod.ext rfl (Prod.ext rfl (by
    rcases hp with h | h <;> simp only [moveBy, h, shift, height_zero, height_one, sub_self, add_zero]))

/-- Polynomial in the abscissa, multiplied by the smooth interior time cutoff. -/
def quadraticOffset (d : ℝ) (a : ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  profile d x.1 * (a.1 * x.2 + a.2 * x.2 ^ 2 / 2)

theorem contDiff_quadraticOffset (d : ℝ) (a : ℝ × ℝ) : ContDiff ℝ ∞ (quadraticOffset d a) := by
  unfold quadraticOffset profile
  fun_prop

theorem quadraticOffset_zero {d : ℝ} (hd : 0 < d) (a : ℝ × ℝ) (x : ℝ) :
    quadraticOffset d a (0, x) = 0 := by
  simp only [quadraticOffset, profile_lower hd (show 0 ≤ d/2 by positivity), zero_mul]

/-- A quadratic correction to logarithmic height, stationary at both times and
on both boundary planes. The central time interval has unit cutoff. -/
def quadraticIsotopy (d : ℝ) (hd : 0 < d) (a : ℝ × ℝ) : AmbientIsotopy :=
  abscissaIsotopy (quadraticOffset d a) (contDiff_quadraticOffset d a) (quadraticOffset_zero hd a)

theorem quadraticIsotopy_endpoint (d hd a) : (quadraticIsotopy d hd a).endpoint = id := by
  funext p
  change (p.1, p.2.1, shift (quadraticOffset d a (1, p.1)) p.2.2) = p
  have he : quadraticOffset d a (1, p.1) = 0 := by
    simp only [quadraticOffset, profile_upper hd (show 1-d/2 ≤ 1 by linarith), zero_mul]
  rw [he, shift_zero]

theorem trans_quadraticIsotopy_endpoint (I : AmbientIsotopy) (d hd a) :
    (I.trans (quadraticIsotopy d hd a)).endpoint = I.endpoint := by
  change (quadraticIsotopy d hd a).endpoint ∘ I.endpoint = I.endpoint
  rw [quadraticIsotopy_endpoint, Function.id_comp]

/-- In the interior time window, the logarithm of the height odds changes by
the specified quadratic polynomial in the actual abscissa of the point. -/
theorem log_odds_quadraticIsotopy {d : ℝ} (hd : 0 < d) (a : ℝ × ℝ) {τ : ℝ}
    (ht : τ ∈ Icc d (1-d)) (p : Space) (hz : p.2.2 ∈ Ioo 0 1) :
    let z := ((quadraticIsotopy d hd a).forward (τ, p)).2.2
    Real.log (z / (1 - z)) = Real.log (p.2.2 / (1 - p.2.2)) + a.1 * p.1 + a.2 * p.1 ^ 2 / 2 := by
  change Real.log (shift _ _ / (1 - shift _ _)) = _
  rw [shift_eq_height _ ⟨hz.1.le, hz.2.le⟩, log_odds_height _ hz]
  simp only [quadraticOffset, profile_middle hd ht.1 ht.2, one_mul]
  ring

/-- Postcomposing any motion with the quadratic perturbation preserves matching
of the numbered pieces, orientations, ordered bases and labels. -/
theorem nonempty_matching_trans_quadraticIsotopy {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
    {I : AmbientIsotopy} (m : ColoredMatching I G H) (d hd a) :
    Nonempty (ColoredMatching (I.trans (quadraticIsotopy d hd a)) G H) := by
  have he := trans_quadraticIsotopy_endpoint I d hd a
  have ht : (I.trans (quadraticIsotopy d hd a)).tangentEndpoint = I.tangentEndpoint := by
    unfold tangentEndpoint
    rw [he]
  exact ⟨{ m with
    band_surface := fun b ↦ ht ▸ m.band_surface b
    band_bases := fun b ↦ by rw [he]; exact m.band_bases b
    annulus_surface := fun b ↦ ht ▸ m.annulus_surface b
    annulus_direction := fun b ↦ he ▸ m.annulus_direction b
    coupon_surface := fun q ↦ ht ▸ m.coupon_surface q
    coupon_bases := fun q e ↦ he ▸ m.coupon_bases q e
    coupon_attachments := fun q e ↦ he ▸ m.coupon_attachments q e }⟩

/-- A single ambient perturbation works simultaneously on a countable family of core
charts parametrized by abscissa. On each chart the logarithmic-height degeneracies
are simple, with only finitely many on every compact subregion. -/
theorem exists_quadraticIsotopy_for_charts {ι : Type*} [Countable ι] (I : AmbientIsotopy)
    (sourcePoint : ι → ℝ × ℝ → Space) (H : ι → ℝ × ℝ → ℝ) (hH : ∀ i, ContDiff ℝ ∞ (H i))
    {U : ι → Set (ℝ × ℝ)} (hU : ∀ i, IsOpen (U i))
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hchart : ∀ i, ∀ x ∈ U i,
      let p := I.forward (x.1, sourcePoint i x)
      x.1 ∈ Icc d (1-d) ∧ p.1 = x.2 ∧ p.2.2 ∈ Ioo 0 1 ∧
        Real.log (p.2.2 / (1-p.2.2)) = H i x) :
    ∃ a : ℝ × ℝ, ‖a‖ < ε ∧
      let J := I.trans (quadraticIsotopy d hd a)
      J.endpoint = I.endpoint ∧ ∀ i,
      let L (x : ℝ × ℝ) :=
        let z := (J.forward (x.1, sourcePoint i x)).2.2
        Real.log (z / (1-z))
      let V := strandDeriv L
      let S := {x : ℝ × ℝ | V x = 0 ∧ strandDeriv V x = 0}
      (∀ x ∈ U i ∩ S, deriv (fun t ↦ V (t, x.2)) x.1 ≠ 0 ∧ strandDeriv (strandDeriv V) x ≠ 0) ∧
      ∀ K ⊆ U i, IsCompact K → (K ∩ S).Finite := by
  obtain ⟨a, ha, hall⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (ℝ × ℝ)) 0 hε).ne'
    (ae_restrict_of_ae (ae_all_iff.mpr fun i ↦ ae_perturbedHeight_simple_degeneracies (hH i)))
  refine ⟨a, by simpa only [Metric.mem_ball, dist_zero_right] using ha,
    trans_quadraticIsotopy_endpoint .., fun i ↦ ?_⟩
  obtain ⟨hgen, hfin⟩ := hall i
  let J := I.trans (quadraticIsotopy d hd a)
  let L (x : ℝ × ℝ) :=
    let z := (J.forward (x.1, sourcePoint i x)).2.2
    Real.log (z / (1-z))
  have he : EqOn L (perturbedHeight (H i) a) (U i) := by
    intro x hx
    obtain ⟨ht, habs, hz, hheight⟩ := hchart i x hx
    have eq := log_odds_quadraticIsotopy hd a ht (I.forward (x.1, sourcePoint i x)) hz
    simpa only [habs, hheight] using! eq
  have hv := strandDeriv_eqOn (hU i) he
  have hacc := strandDeriv_eqOn (hU i) hv
  have hthird := strandDeriv_eqOn (hU i) hacc
  constructor
  · rintro x ⟨hx, hv₀, ha₀⟩
    obtain ⟨ht, hp⟩ := hgen x ⟨(hv hx).symm.trans hv₀, (hacc hx).symm.trans ha₀⟩
    have mem : ∀ᶠ t in 𝓝 x.1, (t, x.2) ∈ U i :=
      (continuous_id.prodMk continuous_const).continuousAt ((hU i).mem_nhds hx)
    have eq : (fun t ↦ strandDeriv L (t, x.2)) =ᶠ[𝓝 x.1]
        (fun t ↦ strandDeriv (perturbedHeight (H i) a) (t, x.2)) := mem.mono fun _ h ↦ hv h
    exact ⟨eq.deriv_eq.trans_ne ht, (hthird hx).trans_ne hp⟩
  · intro K hsub hk
    apply (hfin K hk).subset
    rintro x ⟨hx, hv₀, ha₀⟩
    exact ⟨hx, (hv (hsub hx)).symm.trans hv₀, (hacc (hsub hx)).symm.trans ha₀⟩

end

end Turaev94.RibbonGraphs.HeightTilt
