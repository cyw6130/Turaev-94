/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.RegularProjection
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Height-preserving perturbations of crossings

A shear quadratic in depth has two independent coefficients. For two branches at
height `z`, the coefficients which put them over one another form a line. For three
distinct depths, the two line equations determine both coefficients.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.DepthShear

open Filter MeasureTheory Set
open scoped ContDiff

/-- The new abscissa. The weight vanishes on the two boundary planes. -/
def abscissa (a : ℝ × ℝ) (x y z : ℝ) : ℝ :=
  x + z * (1 - z) * y * (a.1 + a.2 * y)

/-- The shear at ambient-isotopy time `p.1`. -/
def move (a : ℝ × ℝ) (p : ℝ × Space) : Space :=
  (p.2.1 + p.1 * (p.2.2.2 * (1 - p.2.2.2) * p.2.2.1 * (a.1 + a.2 * p.2.2.1)), p.2.2)

theorem contDiff_move (a : ℝ × ℝ) : ContDiff ℝ ∞ (move a) := by
  have y := (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Space) (n := ∞)).snd.fst
  have z := (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Space) (n := ∞)).snd.snd
  exact (contDiff_snd.fst.add (contDiff_fst.mul (((z.mul (contDiff_const.sub z)).mul y).mul
    (contDiff_const.add (contDiff_const.mul y))))).prodMk contDiff_snd.snd

/-- A smooth ambient shear, stationary on the picture plane and on both boundary planes. -/
def ambientIsotopy (a : ℝ × ℝ) : AmbientIsotopy where
  forward := move a
  backward p := move a (-p.1, p.2)
  smooth := contDiff_move a
  smooth_inv := (contDiff_move a).comp (contDiff_fst.neg.prodMk contDiff_snd)
  maps_slab _ _ _ h := h
  inv_maps_slab _ _ _ h := h
  left_inv t _ p _ := Prod.ext (by dsimp [move]; ring) rfl
  right_inv t _ p _ := Prod.ext (by dsimp [move]; ring) rfl
  start p _ := Prod.ext (by simp only [move, zero_mul, add_zero]) rfl
  fixed t _ p h := Prod.ext (by rcases h with h | h <;> simp [move, h]) rfl

theorem endpoint_apply (a : ℝ × ℝ) (p : Space) :
    (ambientIsotopy a).endpoint p = (abscissa a p.1 p.2.1 p.2.2, p.2) := by
  simp only [AmbientIsotopy.endpoint, ambientIsotopy, move, one_mul, abscissa]

private theorem ae_regular_value (F : ℝ × ℝ → ℝ × ℝ) :
    ∀ᵐ a : ℝ × ℝ, ∀ v, DifferentiableAt ℝ F v → F v = a →
      Function.Injective (fderiv ℝ F v) := by
  let S := {v | DifferentiableAt ℝ F v ∧ ¬ Function.Injective (fderiv ℝ F v)}
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  have hn : volume (F '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (s := S) (f := F) (f' := fun v ↦ fderiv ℝ F v)
      (fun _ hv ↦ hv.1.hasFDerivAt.hasFDerivWithinAt)
    intro v hv
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun h ↦ hv.2 (LinearMap.ker_eq_bot.mp h))
  filter_upwards [compl_mem_ae_iff.mpr hn] with a ha v hd he
  by_contra h
  exact ha ⟨v, ⟨hd,h⟩, he⟩

/-- Almost every point of the coefficient plane misses a parametrized curve wherever
that curve is differentiable. -/
private theorem ae_avoids_curve (f : ℝ → ℝ × ℝ) :
    ∀ᵐ a : ℝ × ℝ, ∀ z, DifferentiableAt ℝ f z → f z ≠ a := by
  let F (v : ℝ × ℝ) := f v.1
  filter_upwards [ae_regular_value F] with a ha z hd he
  have hf := hd.hasFDerivAt.comp (f := Prod.fst) (z,(0 : ℝ)) hasFDerivAt_fst
  have inj := ha (z,0) hf.differentiableAt he
  have ker : fderiv ℝ F (z,0) (0,1) = 0 := by
    change fderiv ℝ (f ∘ Prod.fst) (z,0) (0,1) = 0
    rw [hf.fderiv]
    exact map_zero (fderiv ℝ f z)
  exact one_ne_zero (congrArg Prod.snd (inj (ker.trans (map_zero _).symm)))

private theorem ae_line_regular (f g : ℝ → ℝ) :
    ∀ᵐ a : ℝ × ℝ, ∀ z, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      f z = a.1 + a.2 * g z → deriv f z ≠ a.2 * deriv g z := by
  let F (v : ℝ × ℝ) := (f v.1 - v.2 * g v.1, v.2)
  filter_upwards [ae_regular_value F] with a ha z hf hg he hd
  let v := (z,a.2)
  have df : DifferentiableAt ℝ F v :=
    ((hf.comp v differentiableAt_fst).sub
      (differentiableAt_snd.mul (hg.comp v differentiableAt_fst))).prodMk differentiableAt_snd
  have inj := ha v df (Prod.ext (by dsimp [F,v]; linarith only [he]) rfl)
  have dt := df.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z a.2))
  have row := hf.hasDerivAt.sub (hg.hasDerivAt.const_mul a.2)
  have zero : HasDerivAt (fun u ↦ f u - a.2 * g u) 0 z := sub_eq_zero.mpr hd ▸ row
  have ker : fderiv ℝ F v (1,0) = 0 := dt.unique (zero.prodMk (hasDerivAt_const z a.2))
  exact one_ne_zero (congrArg Prod.fst (inj (ker.trans (map_zero _).symm)))

/-- The coefficient of a linear depth shear giving a coincidence at a fixed height. -/
private noncomputable def secant (x y X Y z : ℝ) : ℝ := -(x-X) / (z * (1-z) * (y-Y))

private theorem abscissa_sub (a : ℝ × ℝ) {x y X Y z : ℝ} (hz : z ∈ Ioo 0 1) (hy : y ≠ Y) :
    abscissa a x y z - abscissa a X Y z =
      z * (1-z) * (y-Y) * (a.1 + a.2 * (y+Y) - secant x y X Y z) := by
  have nonzero := mul_ne_zero (mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne') (sub_ne_zero.mpr hy)
  unfold abscissa secant
  rw [mul_sub (z * (1-z) * (y-Y)), mul_div_cancel₀ _ nonzero]
  ring

private theorem secant_differentiableAt {x y X Y : ℝ → ℝ} {z : ℝ}
    (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z)
    (hz : z ∈ Ioo 0 1) (hne : y z ≠ Y z) :
    DifferentiableAt ℝ (fun w ↦ secant (x w) (y w) (X w) (Y w) w) z :=
  (hx.sub hX).neg.div ((differentiableAt_id.mul ((differentiableAt_const (1 : ℝ)).sub
    differentiableAt_id)).mul (hy.sub hY))
    (mul_ne_zero (mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne') (sub_ne_zero.mpr hne))

/-- On two branches parametrized by height, almost every shear makes all their interior
coincidences at distinct depths transverse. Only local differentiability is required. -/
theorem ae_distinct_slopes (x y X Y : ℝ → ℝ) :
    ∀ᵐ a : ℝ × ℝ, ∀ z ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ x z → DifferentiableAt ℝ y z →
      DifferentiableAt ℝ X z → DifferentiableAt ℝ Y z → y z ≠ Y z →
      abscissa a (x z) (y z) z = abscissa a (X z) (Y z) z →
      deriv (fun w ↦ abscissa a (x w) (y w) w) z ≠
        deriv (fun w ↦ abscissa a (X w) (Y w) w) z := by
  let f w := secant (x w) (y w) (X w) (Y w) w
  let g w := y w + Y w
  let W w := w * (1-w) * (y w-Y w)
  filter_upwards [ae_line_regular f g] with a ha z hz hx hy hX hY hne he hd
  have hf := secant_differentiableAt hx hy hX hY hz hne
  have hg : DifferentiableAt ℝ g z := hy.add hY
  have hw : W z ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne') (sub_ne_zero.mpr hne)
  have hw' := (differentiableAt_id.mul ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id)).mul
    (hy.sub hY)
  have atZ := abscissa_sub a (x := x z) (X := X z) hz hne
  rw [he, sub_self] at atZ
  have intercept : a.1 + a.2 * g z - f z = 0 := (mul_eq_zero.mp atZ.symm).resolve_left hw
  have good := ha z hf hg (sub_eq_zero.mp intercept).symm
  have diff {X Y : ℝ → ℝ} (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
      DifferentiableAt ℝ (fun w ↦ abscissa a (X w) (Y w) w) z :=
    hX.add (((differentiableAt_id.mul ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id)).mul hY).mul
      ((differentiableAt_const a.1).add ((differentiableAt_const a.2).mul hY)))
  have eq : (fun w ↦ abscissa a (x w) (y w) w - abscissa a (X w) (Y w) w) =ᶠ[nhds z]
      fun w ↦ W w * (a.1 + a.2 * g w - f w) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz,
      (isOpen_ne_fun (f := Prod.fst) (g := Prod.snd) continuous_fst continuous_snd).mem_nhds
        (x := (y z,Y z)) hne |> (hy.continuousAt.prodMk hY.continuousAt).preimage_mem_nhds]
      with w hzw hyw
    exact abscissa_sub a hzw hyw
  have zero := ((diff hx hy).hasDerivAt.sub (diff hX hY).hasDerivAt).congr_deriv
    (sub_eq_zero.mpr hd)
  have dz := hw'.hasDerivAt.mul (((hasDerivAt_const z a.1).add (hg.hasDerivAt.const_mul a.2)).sub
    hf.hasDerivAt)
  have de := (zero.congr_of_eventuallyEq eq.symm).unique dz
  change 0 = deriv W z * (a.1 + a.2 * g z - f z) +
    W z * (0 + a.2 * deriv g z - deriv f z) at de
  rw [intercept, mul_zero, zero_add, zero_add] at de
  exact good ((sub_eq_zero.mp ((mul_eq_zero.mp de.symm).resolve_left hw)).symm)

/-- Almost every quadratic depth shear separates any three differentiable height graphs
with pairwise distinct depths at every common interior height. -/
theorem ae_no_triple (x y X Y u v : ℝ → ℝ) :
    ∀ᵐ a : ℝ × ℝ, ∀ z ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ x z → DifferentiableAt ℝ y z → DifferentiableAt ℝ X z →
      DifferentiableAt ℝ Y z → DifferentiableAt ℝ u z → DifferentiableAt ℝ v z →
      y z ≠ Y z → y z ≠ v z → Y z ≠ v z →
      abscissa a (x z) (y z) z = abscissa a (X z) (Y z) z →
      abscissa a (x z) (y z) z ≠ abscissa a (u z) (v z) z := by
  let f w := secant (x w) (y w) (X w) (Y w) w
  let g w := secant (x w) (y w) (u w) (v w) w
  let b w := (f w - g w) / (Y w - v w)
  let F w := (f w - b w * (y w + Y w), b w)
  filter_upwards [ae_avoids_curve F] with a ha z hz hx hy hX hY hu hv h₁ h₂ h₃ he₁ he₂
  have df := secant_differentiableAt hx hy hX hY hz h₁
  have dg := secant_differentiableAt hx hy hu hv hz h₂
  have db : DifferentiableAt ℝ b z := (df.sub dg).div (hY.sub hv) (sub_ne_zero.mpr h₃)
  have line {x' y' : ℝ} (hne : y z ≠ y') (he : abscissa a (x z) (y z) z = abscissa a x' y' z) :
      a.1 + a.2 * (y z + y') = secant (x z) (y z) x' y' z := by
    have eq := abscissa_sub a (x := x z) (X := x') hz hne
    rw [he, sub_self] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left
      (mul_ne_zero (mul_ne_zero hz.1.ne' (sub_pos.mpr hz.2).ne') (sub_ne_zero.mpr hne)))
  have l₁ : a.1 + a.2 * (y z + Y z) = f z := line h₁ he₁
  have l₂ : a.1 + a.2 * (y z + v z) = g z := line h₂ he₂
  have hb : b z = a.2 := (div_eq_iff (sub_ne_zero.mpr h₃)).mpr (by linarith only [l₁,l₂])
  apply ha z ((df.sub (db.mul (hy.add hY))).prodMk db)
  exact Prod.ext (by change f z - b z * (y z + Y z) = _; rw [hb]; linarith only [l₁]) hb

end Turaev94.RibbonGraphs.DepthShear
