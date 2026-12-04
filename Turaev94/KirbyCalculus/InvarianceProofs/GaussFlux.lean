/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The area integral of a periodic spherical homotopy

Integrate the oriented area form on the unit sphere over a square of parameters.
In a smooth homotopy its pullback has zero divergence in time and the two spatial
parameters. The fluxes on opposite spatial faces cancel by periodicity.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs MeasureTheory Set Function
open scoped ContDiff

noncomputable section

private abbrev Cube := Fin 3 → ℝ
private abbrev Square := Fin 2 → ℝ

private def dot (a b : Space) : ℝ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

private theorem volume_eq_zero_of_tangent {u a b c : Space} (hu : dot u u = 1)
    (ha : dot u a = 0) (hb : dot u b = 0) (hc : dot u c = 0) :
    orientedVolume a b c = 0 := by
  have coord (i : Fin 3) : ![u.1,u.2.1,u.2.2] i * orientedVolume a b c = 0 := by
    unfold orientedVolume
    unfold dot at ha hb hc
    fin_cases i
    · change u.1 * _ = 0
      linear_combination (b.2.1*c.2.2-b.2.2*c.2.1)*ha +
        (a.2.2*c.2.1-a.2.1*c.2.2)*hb + (a.2.1*b.2.2-a.2.2*b.2.1)*hc
    · change u.2.1 * _ = 0
      linear_combination (b.2.2*c.1-b.1*c.2.2)*ha +
        (a.1*c.2.2-a.2.2*c.1)*hb + (a.2.2*b.1-a.1*b.2.2)*hc
    · change u.2.2 * _ = 0
      linear_combination (b.1*c.2.1-b.2.1*c.1)*ha +
        (a.2.1*c.1-a.1*c.2.1)*hb + (a.1*b.2.1-a.2.1*b.1)*hc
  by_contra hn
  have h (i : Fin 3) := (mul_eq_zero.mp (coord i)).resolve_right hn
  have h₀ : u.1 = 0 := h 0
  have h₁ : u.2.1 = 0 := h 1
  have h₂ : u.2.2 = 0 := h 2
  simp [dot,h₀,h₁,h₂] at hu

private theorem deriv_fst {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → U × V} {p : U × V} {t : ℝ}
    (h : HasDerivAt f p t) : HasDerivAt (fun x ↦ (f x).1) p.1 t :=
  (ContinuousLinearMap.fst ℝ U V).hasFDerivAt.comp_hasDerivAt t h

private theorem deriv_snd {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → U × V} {p : U × V} {t : ℝ}
    (h : HasDerivAt f p t) : HasDerivAt (fun x ↦ (f x).2) p.2 t :=
  (ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp_hasDerivAt t h

private theorem volume_deriv {f g h : ℝ → Space} {a b c : Space}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hh : HasDerivAt h c 0) :
    HasDerivAt (fun t ↦ orientedVolume (f t) (g t) (h t))
      (orientedVolume a (g 0) (h 0) + orientedVolume (f 0) b (h 0) +
        orientedVolume (f 0) (g 0) c) 0 := by
  unfold orientedVolume
  have gx := deriv_fst hg
  have gy := deriv_fst (deriv_snd hg)
  have gz := deriv_snd (deriv_snd hg)
  have hx := deriv_fst hh
  have hy := deriv_fst (deriv_snd hh)
  have hz := deriv_snd (deriv_snd hh)
  have dx := (deriv_fst hf).mul ((gy.mul hz).sub (gz.mul hy))
  have dy := (deriv_fst (deriv_snd hf)).mul ((gx.mul hz).sub (gz.mul hx))
  have dz := (deriv_snd (deriv_snd hf)).mul ((gx.mul hy).sub (gy.mul hx))
  convert (dx.sub dy).add dz using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  ring

private abbrev axis {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

private def velocity (q : Cube → Space) (i : Fin 3) (x : Cube) : Space :=
  fderiv ℝ q x (axis i)

private theorem smooth_partial {q : Cube → Space} (hq : ContDiff ℝ ∞ q) (i : Fin 3) :
    ContDiff ℝ ∞ (velocity q i) :=
  (hq.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {f : (Fin n → ℝ) → V} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  simpa [Function.comp_def, Pi.add_def] using (show DifferentiableAt ℝ f (x + (0 : ℝ) • v) by simpa).hasFDerivAt.comp_hasDerivAt 0 h

private theorem tangent {q : Cube → Space} (hq : ContDiff ℝ ∞ q)
    (unit : ∀ x, dot (q x) (q x) = 1) (x : Cube) (i : Fin 3) :
    dot (q x) (velocity q i x) = 0 := by
  have h := along (hq.differentiable (by simp) x) (axis i)
  have d := ((((deriv_fst h).mul (deriv_fst h)).add ((deriv_fst (deriv_snd h)).mul (deriv_fst (deriv_snd h)))).add ((deriv_snd (deriv_snd h)).mul (deriv_snd (deriv_snd h)))).deriv
  change deriv (fun t : ℝ ↦ dot (q (x+t • axis i)) (q (x+t • axis i))) 0 = _ at d
  simp only [unit,deriv_const,zero_smul,add_zero] at d
  unfold dot velocity
  linarith

private def flux (L : Space →L[ℝ] Space) (q : Cube → Space) (i : Fin 3) (x : Cube) : ℝ :=
  orientedVolume (L (q x)) (velocity q (i+1) x) (velocity q (i+2) x)

private theorem smooth_flux (L : Space →L[ℝ] Space) {q : Cube → Space} (hq : ContDiff ℝ ∞ q) (i : Fin 3) :
    ContDiff ℝ ∞ (flux L q i) := by
  have hj := smooth_partial hq (i+1)
  have hk := smooth_partial hq (i+2)
  unfold flux orientedVolume
  fun_prop

private theorem flux_deriv (L : Space →L[ℝ] Space) {q : Cube → Space} (hq : ContDiff ℝ ∞ q) (x : Cube) (i : Fin 3) :
    fderiv ℝ (flux L q i) x (axis i) =
      orientedVolume (L (velocity q i x)) (velocity q (i+1) x) (velocity q (i+2) x) +
      orientedVolume (L (q x)) (fderiv ℝ (velocity q (i+1)) x (axis i)) (velocity q (i+2) x) +
      orientedVolume (L (q x)) (velocity q (i+1) x) (fderiv ℝ (velocity q (i+2)) x (axis i)) := by
  have d := volume_deriv (L.hasFDerivAt.comp_hasDerivAt 0 (along (hq.differentiable (by simp) x) (axis i)))
    (along ((smooth_partial hq (i+1)).differentiable (by simp) x) (axis i))
    (along ((smooth_partial hq (i+2)).differentiable (by simp) x) (axis i))
  exact (along ((smooth_flux L hq i).differentiable (by simp) x) (axis i)).unique
    (by simpa [flux,velocity] using d)

private theorem mixed {q : Cube → Space} (hq : ContDiff ℝ ∞ q) (x : Cube) (i j : Fin 3) :
    fderiv ℝ (velocity q i) x (axis j) = fderiv ℝ (velocity q j) x (axis i) := by
  have d := (hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have eq (k l : Fin 3) :
      fderiv ℝ (velocity q k) x (axis l) = fderiv ℝ (fderiv ℝ q) x (axis l) (axis k) := by
    unfold velocity
    rw [fderiv_clm_apply d (differentiableAt_const (axis k))]
    simp
  rw [eq,eq]
  exact hq.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private theorem div_flux (L : Space →L[ℝ] Space) {q : Cube → Space} (hq : ContDiff ℝ ∞ q)
    (x : Cube) (van : ∑ i : Fin 3, orientedVolume (L (velocity q i x))
      (velocity q (i+1) x) (velocity q (i+2) x) = 0) :
    ∑ i, fderiv ℝ (flux L q i) x (axis i) = 0 := by
  simp only [flux_deriv L hq,Finset.sum_add_distrib,van,zero_add]
  simp only [Fin.sum_univ_three]
  norm_num [Fin.reduceAdd]
  rw [mixed hq x 1 0,mixed hq x 2 1,mixed hq x 2 0]
  unfold orientedVolume
  ring

private def fluxIntegral (L : Space →L[ℝ] Space) (q : Square → Space) : ℝ :=
  ∫ x in Icc (0 : Square) 1, orientedVolume (L (q x))
    (fderiv ℝ q x (axis 0)) (fderiv ℝ q x (axis 1))

/-- Integral of the radial flux over a parametrized square. For a smooth map
to the unit sphere this integrates its oriented spherical area. -/
def sphericalAreaIntegral (q : (Fin 2 → ℝ) → Space) : ℝ :=
  ∫ x in Icc (0 : Fin 2 → ℝ) 1, orientedVolume (q x)
    (fderiv ℝ q x (Pi.single 0 1)) (fderiv ℝ q x (Pi.single 1 1))

private abbrev face (t : ℝ) : Square → Cube := Fin.cons (α := fun _ : Fin 3 ↦ ℝ) t

private theorem smooth_face (r : ℝ) : ContDiff ℝ ∞ (face r : Square → Cube) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases contDiff_const (fun j ↦ ?_) i
  exact contDiff_apply ℝ (fun _ ↦ ℝ) j

private theorem time_flux (L : Space →L[ℝ] Space) {q : Cube → Space} (hq : ContDiff ℝ ∞ q) (r : ℝ) :
    fluxIntegral L (q ∘ face r) =
      ∫ x in Icc (0 : Square) 1, flux L q 0 (face r x) := by
  have eq (x : Square) (i : Fin 2) :
      fderiv ℝ (q ∘ face r) x (axis i) = velocity q i.succ (face r x) := by
    have d := along ((hq.comp (smooth_face r)).differentiable (by simp) x) (axis i)
    have e := along (hq.differentiable (by simp) (face r x)) (axis i.succ)
    have move (t : ℝ) : face r (x+t • axis i) = (face r x + t • axis i.succ : Cube) := by
      ext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [axis]
      · simp [axis,Pi.single_apply]
    exact d.unique (by simpa only [Function.comp_apply,move,velocity] using e)
  unfold fluxIntegral
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  change orientedVolume _ (fderiv ℝ _ x (axis 0)) (fderiv ℝ _ x (axis 1)) = _
  rw [eq,eq]
  rfl

private theorem flux_period (L : Space →L[ℝ] Space) {q : Cube → Space} (i : Fin 3)
    (period : ∀ x, q (x + axis i) = q x) (u : Square) :
    flux L q i (i.insertNth 1 u) = flux L q i (i.insertNth 0 u) := by
  have trans : i.insertNth 1 u = (i.insertNth 0 u + axis i : Cube) := by
    ext j
    refine i.succAboveCases ?_ (fun k ↦ ?_) j
    · simp [axis]
    · simp [axis,Fin.succAbove_ne]
  have diff (x : Cube) : fderiv ℝ q (x + axis i) = fderiv ℝ q x := by
    rw [← fderiv_comp_add_right,funext period]
  simp only [trans,flux,velocity,period,diff]

private theorem fluxIntegral_eq (L : Space →L[ℝ] Space) (q : Cube → Space) (hq : ContDiff ℝ ∞ q)
    (period : ∀ (i : Fin 2) x, q (x + axis i.succ) = q x)
    (sum : ∀ x, ∑ i : Fin 3, orientedVolume (L (velocity q i x))
      (velocity q (i+1) x) (velocity q (i+2) x) = 0) :
    fluxIntegral L (q ∘ face 1) = fluxIntegral L (q ∘ face 0) := by
  have van (x) := div_flux L hq x (sum x)
  have h := integral_divergence_of_hasFDerivAt_off_countable' (0 : Cube) 1
    (by intro i; exact zero_le_one) (flux L q) (fun i ↦ fderiv ℝ (flux L q i)) ∅ countable_empty
    (fun i ↦ (smooth_flux L hq i).continuous.continuousOn)
    (fun x _ i ↦ ((smooth_flux L hq i).differentiable (by simp) x).hasFDerivAt)
    (by simpa only [van] using (integrableOn_zero : IntegrableOn (fun _ : Cube ↦ (0 : ℝ)) _))
  have p₁ := flux_period L (q := q) 1 (period 0)
  have p₂ := flux_period L (q := q) 2 (period 1)
  change (∫ x in Icc (0 : Cube) 1, ∑ i, fderiv ℝ (flux L q i) x (axis i)) =
    ∑ i : Fin 3, ((∫ x in Icc (0 : Square) 1, flux L q i (i.insertNth 1 x)) -
      ∫ x in Icc (0 : Square) 1, flux L q i (i.insertNth 0 x)) at h
  simp only [van,integral_zero,Fin.sum_univ_three,p₁,p₂,sub_self,add_zero,
    Fin.insertNth_zero'] at h
  rw [time_flux L hq,time_flux L hq]
  exact sub_eq_zero.mp h.symm


/-- Opposite spatial faces of the period cube cancel. The two time slices
therefore have the same oriented spherical area. -/
theorem sphericalAreaIntegral_eq_of_homotopy (q : (Fin 3 → ℝ) → Space)
    (hq : ContDiff ℝ ∞ q)
    (unit : ∀ x, (q x).1 ^ 2 + (q x).2.1 ^ 2 + (q x).2.2 ^ 2 = 1)
    (period : ∀ (i : Fin 2) x, q (x + Pi.single i.succ 1) = q x) :
    sphericalAreaIntegral (q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (1 : ℝ)) =
      sphericalAreaIntegral (q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (0 : ℝ)) := by
  apply fluxIntegral_eq (.id ℝ Space) q hq period
  intro x
  apply Finset.sum_eq_zero
  intro i _
  have hu (x) : dot (q x) (q x) = 1 := by simpa [dot,sq] using unit x
  exact volume_eq_zero_of_tangent (hu x)
    (tangent hq hu x i) (tangent hq hu x (i+1)) (tangent hq hu x (i+2))

private def firstCoordinate : Space →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod 0

/-- Integral of the first coordinate against the oriented area of the last
two coordinates on a parameter square. -/
def projectedAreaIntegral (q : (Fin 2 → ℝ) → Space) : ℝ :=
  ∫ x in Icc (0 : Fin 2 → ℝ) 1, orientedVolume ((q x).1,0,0)
    (fderiv ℝ q x (Pi.single 0 1)) (fderiv ℝ q x (Pi.single 1 1))

theorem projectedAreaIntegral_eq_integral (q : (Fin 2 → ℝ) → Space) :
    projectedAreaIntegral q = ∫ x in Icc (0 : Fin 2 → ℝ) 1,
      (q x).1 * ((fderiv ℝ q x (Pi.single 0 1)).2.1 * (fderiv ℝ q x (Pi.single 1 1)).2.2 -
        (fderiv ℝ q x (Pi.single 0 1)).2.2 * (fderiv ℝ q x (Pi.single 1 1)).2.1) := by
  simp [projectedAreaIntegral,orientedVolume]

/-- In a periodic homotopy whose three partial velocities span zero volume,
the projected weighted area agrees on both end faces. -/
theorem projectedAreaIntegral_eq_of_homotopy (q : (Fin 3 → ℝ) → Space)
    (hq : ContDiff ℝ ∞ q)
    (rank : ∀ x, orientedVolume (fderiv ℝ q x (Pi.single 0 1))
      (fderiv ℝ q x (Pi.single 1 1)) (fderiv ℝ q x (Pi.single 2 1)) = 0)
    (period : ∀ (i : Fin 2) x, q (x + Pi.single i.succ 1) = q x) :
    projectedAreaIntegral (q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (1 : ℝ)) =
      projectedAreaIntegral (q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (0 : ℝ)) := by
  apply fluxIntegral_eq firstCoordinate q hq period
  intro x
  simp only [Fin.sum_univ_three]
  norm_num [Fin.reduceAdd,firstCoordinate,orientedVolume,velocity,axis]
  unfold orientedVolume at rank
  linear_combination rank x

private theorem volume_map_zero {A : Space →L[ℝ] Space} {a b c : Space}
    (h : orientedVolume a b c = 0) : orientedVolume (A a) (A b) (A c) = 0 := by
  have decomp (v : Space) : A v = v.1 • A (1,0,0) + v.2.1 • A (0,1,0) + v.2.2 • A (0,0,1) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    exact congrArg A (by ext <;> simp)
  calc
    _ = orientedVolume (A (1,0,0)) (A (0,1,0)) (A (0,0,1)) * orientedVolume a b c := by
      rw [decomp a,decomp b,decomp c]
      dsimp [orientedVolume]
      ring
    _ = 0 := by rw [h,mul_zero]

/-- Any smooth test map on the sphere gives a homotopy-invariant projected
area. Taking the test map supported in a cap isolates a regular-value fiber. -/
theorem projectedAreaIntegral_comp_eq_of_spherical_homotopy (q : (Fin 3 → ℝ) → Space)
    (hq : ContDiff ℝ ∞ q)
    (unit : ∀ x, (q x).1 ^ 2 + (q x).2.1 ^ 2 + (q x).2.2 ^ 2 = 1)
    (period : ∀ (i : Fin 2) x, q (x + Pi.single i.succ 1) = q x)
    (w : Space → Space) (hw : ContDiff ℝ ∞ w) :
    projectedAreaIntegral (w ∘ q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (1 : ℝ)) =
      projectedAreaIntegral (w ∘ q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (0 : ℝ)) := by
  apply projectedAreaIntegral_eq_of_homotopy (w ∘ q) (hw.comp hq) _
    (fun i x ↦ congrArg w (period i x))
  intro x
  have hu (x) : dot (q x) (q x) = 1 := by simpa [dot,sq] using unit x
  rw [fderiv_comp x (hw.differentiable (by simp) _) (hq.differentiable (by simp) x)]
  exact volume_map_zero (volume_eq_zero_of_tangent (hu x) (tangent hq hu x 0)
    (tangent hq hu x 1) (tangent hq hu x 2))

end
end Turaev94.KirbyCalculus
