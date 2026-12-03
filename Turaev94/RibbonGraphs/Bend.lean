/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Smooth cups and caps

A planar half-annulus between the two boundary slots gives the elementary bend of I.2.3.
The radial profile is flattened to parallel vertical edges at both ends.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Bend

open Set
open scoped ContDiff

noncomputable section

def leftWeight (t : ℝ) := 1-Real.smoothTransition (8*t-1)
def rightWeight (t : ℝ) := Real.smoothTransition (8*t-6)
def normalizer (t : ℝ) := 1 - leftWeight t*(2*t) + rightWeight t*(2*t-2)

theorem smooth_normalizer : ContDiff ℝ ∞ normalizer := by
  have hL : ContDiff ℝ ∞ leftWeight :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hR : ContDiff ℝ ∞ rightWeight := Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (contDiff_const.sub (hL.mul (contDiff_const.mul contDiff_id))).add
    (hR.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem normalizer_lo {t : ℝ} (h : t ≤ 1/8) : normalizer t = 1-2*t := by
  have hl := Real.smoothTransition.zero_of_nonpos (show 8*t-1 ≤ 0 by linarith)
  have hr := Real.smoothTransition.zero_of_nonpos (show 8*t-6 ≤ 0 by linarith)
  simp only [normalizer,leftWeight,rightWeight,hl,hr,sub_zero,one_mul,zero_mul,add_zero]

theorem normalizer_hi {t : ℝ} (h : 7/8 ≤ t) : normalizer t = 2*t-1 := by
  have hl := Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-1 by linarith)
  have hr := Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-6 by linarith)
  simp only [normalizer,leftWeight,rightWeight,hl,hr,sub_self,one_mul,zero_mul,sub_zero]
  ring

theorem normalizer_lower (t : ℝ) : 1/2 ≤ normalizer t := by
  by_cases lo : t ≤ 1/8
  · rw [normalizer_lo lo]
    linarith
  by_cases hi : 7/8 ≤ t
  · rw [normalizer_hi hi]
    linarith
  by_cases a : t ≤ 1/4
  · have hr := Real.smoothTransition.zero_of_nonpos (show 8*t-6 ≤ 0 by linarith)
    have hl := Real.smoothTransition.nonneg (8*t-1)
    unfold normalizer leftWeight rightWeight
    rw [hr,zero_mul,add_zero]
    nlinarith [mul_nonneg hl (show 0 ≤ t by linarith)]
  by_cases b : t ≤ 3/4
  · have hr := Real.smoothTransition.zero_of_nonpos (show 8*t-6 ≤ 0 by linarith)
    have hl := Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-1 by linarith)
    norm_num [normalizer,leftWeight,rightWeight,hl,hr]
  · have hl := Real.smoothTransition.one_of_one_le (show 1 ≤ 8*t-1 by linarith)
    have hr := Real.smoothTransition.le_one (8*t-6)
    unfold normalizer leftWeight rightWeight
    rw [hl,sub_self,zero_mul,sub_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 2-2*t by linarith)]

theorem normalizer_pos (t : ℝ) : 0 < normalizer t := by linarith [normalizer_lower t]

theorem normalizer_upper {t : ℝ} (h : t ∈ Icc 0 1) : normalizer t ≤ 1 := by
  have l : 0 ≤ leftWeight t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have r : 0 ≤ rightWeight t := Real.smoothTransition.nonneg _
  unfold normalizer
  nlinarith [mul_nonneg l h.1,mul_nonneg r (sub_nonneg.mpr h.2)]

def radial (s : ℝ) : ℝ := 2/5+(1/5)*s
def scale (p : ℝ × ℝ) := radial p.1 / normalizer p.2
def dirX (t : ℝ) := 2*t-1
def dirZ (t : ℝ) := t*(t-1)

/-- `flip = -1` is a half turn in the picture plane, turning a cup into a cap. -/
def param (flip level : ℝ) (p : ℝ × ℝ) : Space :=
  (3/2 + flip*scale p*dirX p.2, 0, level+flip*scale p*dirZ p.2)

theorem scale_pos {s t : ℝ} (hs : s ∈ Icc 0 1) : 0 < scale (s,t) :=
  div_pos (by unfold radial; linarith [hs.1]) (normalizer_pos t)

theorem smooth_scale : ContDiff ℝ ∞ scale :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).div (smooth_normalizer.comp contDiff_snd)
    (fun p ↦ (normalizer_pos p.2).ne')

theorem smooth_param (f z : ℝ) : ContDiff ℝ ∞ (param f z) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ dirX p.2) := (contDiff_const.mul contDiff_snd).sub contDiff_const
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ dirZ p.2) := contDiff_snd.mul (contDiff_snd.sub contDiff_const)
  exact (contDiff_const.add ((contDiff_const.mul smooth_scale).mul hx)).prodMk
    (contDiff_const.prodMk (contDiff_const.add ((contDiff_const.mul smooth_scale).mul hz)))

theorem param_injOn {f z : ℝ} (hf : f ≠ 0) : InjOn (param f z) unitSquare := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩ ⟨u,v⟩ ⟨hu,hv⟩ h
  have hx := congrArg Prod.fst h
  have hz := congrArg (fun p : Space ↦ p.2.2) h
  change 3/2 + f*scale (s,t)*dirX t = 3/2+f*scale (u,v)*dirX v at hx
  change z+f*scale (s,t)*dirZ t = z+f*scale (u,v)*dirZ v at hz
  rw [add_right_inj,mul_assoc,mul_assoc,mul_right_inj' hf] at hx hz
  have h₁ := scale_pos (t := t) hs
  have h₂ := scale_pos (t := v) hu
  have collinear : dirX t * dirZ v = dirX v * dirZ t := by
    apply mul_left_cancel₀ h₁.ne'
    linear_combination dirZ v * hx - dirX v * hz
  have factor : (v-t)*(t*v+(1-t)*(1-v)) = 0 := by
    unfold dirX dirZ at collinear
    linear_combination collinear
  have eq : t = v := by
    rcases mul_eq_zero.mp factor with e|e
    · linarith
    have htv : t*v=0 := by
      nlinarith [mul_nonneg (show 0 ≤ t from ht.1) (show 0 ≤ v from hv.1),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hv.2)]
    have htv' : (1-t)*(1-v)=0 := by nlinarith [e,htv]
    rcases mul_eq_zero.mp htv with ht₀|hv₀ <;> rcases mul_eq_zero.mp htv' with ht₁|hv₁ <;>
      unfold dirX at hx <;> nlinarith
  subst v
  have neq : dirX t ≠ 0 ∨ dirZ t ≠ 0 := by
    by_cases h : dirX t = 0
    · right
      unfold dirX at h
      unfold dirZ
      have t' : t = 1/2 := by linarith
      rw [t']
      norm_num
    · exact Or.inl h
  have eqR : scale (s,t) = scale (u,t) := by
    rcases neq with q|q
    · exact mul_right_cancel₀ q hx
    · exact mul_right_cancel₀ q hz
  have hsu : radial s = radial u := (div_left_inj' (normalizer_pos t).ne').1 eqR
  exact Prod.ext (by unfold radial at hsu; linarith) rfl

def inverseWidth (t : ℝ) := (normalizer t)⁻¹

theorem smooth_inverseWidth : ContDiff ℝ ∞ inverseWidth := smooth_normalizer.inv fun t ↦ (normalizer_pos t).ne'

def differential (f : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Space :=
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  let ds := radial p.1 • (deriv inverseWidth p.2 • dz) + inverseWidth p.2 • ((1/5 : ℝ) • dx)
  let scale' := f • ds
  (((f*scale p) • ((2:ℝ) • dz)) + dirX p.2 • scale').prod
    ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (((f*scale p) • ((2*p.2-1) • dz)) + dirZ p.2 • scale'))

theorem fderiv_param (f z : ℝ) (p : ℝ × ℝ) : fderiv ℝ (param f z) p = differential f p := by
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hr : HasFDerivAt (fun v : ℝ × ℝ ↦ radial v.1) ((1/5:ℝ) • dx) p :=
    (dx.hasFDerivAt.const_mul (1/5:ℝ)).const_add (2/5:ℝ)
  have hw := (smooth_inverseWidth.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p dz.hasFDerivAt
  have hs : HasFDerivAt scale
      (radial p.1 • (deriv inverseWidth p.2 • dz) + inverseWidth p.2 • ((1/5:ℝ) • dx)) p := by
    rw [show scale = fun v : ℝ × ℝ ↦ radial v.1 * inverseWidth v.2 from
      funext (fun _ ↦ div_eq_mul_inv _ _)]
    exact hr.mul hw
  have hx : HasFDerivAt (dirX ∘ Prod.snd) ((2:ℝ) • dz) p := (dz.hasFDerivAt.const_mul 2).sub_const 1
  have hz : HasFDerivAt (dirZ ∘ Prod.snd) ((2*p.2-1) • dz) p := by
    have he : (2*p.2-1) • dz = p.2 • dz + (p.2-1) • dz := by
      rw [←add_smul]
      congr 1
      ring
    rw [he]
    exact dz.hasFDerivAt.mul (dz.hasFDerivAt.sub_const 1)
  exact (((hs.const_mul f).mul hx).const_add (3/2:ℝ) |>.prodMk
    ((hasFDerivAt_const (0:ℝ) p).prodMk (((hs.const_mul f).mul hz).const_add z))).fderiv

theorem jacobian_pos {f z : ℝ} (hf : f ≠ 0) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    0 < orientedVolume (fderiv ℝ (param f z) p (1,0)) (fderiv ℝ (param f z) p (0,1)) (0,-1,0) := by
  rw [fderiv_param]
  have hσ : 0 < scale p := scale_pos hp.1
  have hμ : 0 < inverseWidth p.2 := inv_pos.mpr (normalizer_pos p.2)
  have ht : 0 < dirX p.2 * (2*p.2-1) - 2*dirZ p.2 := by
    unfold dirX dirZ
    nlinarith [sq_nonneg (p.2-1/2)]
  have he : orientedVolume (differential f p (1,0)) (differential f p (0,1)) (0,-1,0) =
      f^2 * scale p * inverseWidth p.2 / 5 * (dirX p.2*(2*p.2-1)-2*dirZ p.2) := by
    norm_num [differential,orientedVolume]
    ring
  rw [he]
  positivity

theorem injective_of_jacobian_pos (L : (ℝ × ℝ) →L[ℝ] Space)
    (h : 0 < orientedVolume (L (1,0)) (L (0,1)) (0,-1,0)) : Function.Injective L := by
  have hdet : (L (1,0)).1*(L (0,1)).2.2 - (L (1,0)).2.2*(L (0,1)).1 ≠ 0 := by
    norm_num [orientedVolume] at h
    linarith
  have form (p : ℝ × ℝ) : L p = p.1 • L (1,0) + p.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  intro a b hab
  rw [form a,form b] at hab
  have hx := congrArg Prod.fst hab
  have hz := congrArg (fun q : Space ↦ q.2.2) hab
  change a.1*(L (1,0)).1 + a.2*(L (0,1)).1 = b.1*(L (1,0)).1+b.2*(L (0,1)).1 at hx
  change a.1*(L (1,0)).2.2+a.2*(L (0,1)).2.2 = b.1*(L (1,0)).2.2+b.2*(L (0,1)).2.2 at hz
  apply Prod.ext <;> apply mul_right_cancel₀ hdet
  · linear_combination (L (0,1)).2.2*hx - (L (0,1)).1*hz
  · linear_combination (L (1,0)).1*hz - (L (1,0)).2.2*hx

def band (f z : ℝ) (hf : f ≠ 0) (start : Base) : Band where
  param := param f z
  smooth := smooth_param _ _
  immersion _ h := injective_of_jacobian_pos _ (jacobian_pos hf h)
  embedding := param_injOn hf
  start := start


def drop (s t : ℝ) := -(scale (s,t)*dirZ t)

theorem drop_zero (s : ℝ) : drop s 0 = 0 ∧ drop s 1 = 0 := by norm_num [drop,dirZ]

theorem drop_bounds {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : drop s t ∈ Icc 0 (3/10) := by
  have hr : radial s ≤ 3/5 := by unfold radial; linarith [hs.2]
  have hσ : scale (s,t) ≤ 6/5 := (div_le_iff₀ (normalizer_pos t)).2 (by linarith [normalizer_lower t])
  have hb : dirZ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr ht.2)
  have hb' : -(1/4) ≤ dirZ t := by unfold dirZ; nlinarith [sq_nonneg (t-1/2)]
  have hσ' := scale_pos (t := t) hs
  unfold drop
  exact ⟨neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hσ'.le hb),
    by nlinarith [mul_nonneg hσ'.le (sub_nonneg.mpr hb')]⟩

theorem drop_away {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc (1/8) (7/8)) :
    1/50 < drop s t := by
  have hσ : 2/5 ≤ scale (s,t) := (le_div_iff₀ (normalizer_pos t)).2 (by
    unfold radial
    linarith [hs.1,normalizer_upper (t := t) ⟨by linarith [ht.1],by linarith [ht.2]⟩])
  have hb : dirZ t ≤ -(7/64) := by
    unfold dirZ
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  unfold drop
  nlinarith [mul_nonneg (scale_pos (t := t) hs).le (sub_nonneg.mpr hb)]

theorem horizontal_lo {s t : ℝ} (h : t ≤ 1/8) : scale (s,t)*dirX t = -radial s := by
  unfold scale dirX
  dsimp only
  rw [normalizer_lo h]
  rw [show 2*t-1 = -(1-2*t) by ring, mul_neg, div_mul_cancel₀ _ (by linarith)]

theorem horizontal_hi {s t : ℝ} (h : 7/8 ≤ t) : scale (s,t)*dirX t = radial s := by
  unfold scale dirX
  dsimp only
  rw [normalizer_hi h,div_mul_cancel₀]
  linarith

theorem exists_lo {s h : ℝ} (hs : s ∈ Icc 0 1) (hh : h ∈ Icc 0 (1/50)) :
    ∃ t ∈ Icc 0 (1/8), drop s t = h := by
  have hc : Continuous (drop s) := by
    unfold drop dirZ
    exact ((smooth_scale.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_id.mul (continuous_id.sub continuous_const))).neg
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/8) hc.continuousOn
  exact ⟨by rw [(drop_zero s).1]; exact hh.1,hh.2.trans (drop_away hs (t := 1/8) (by norm_num)).le⟩

theorem exists_hi {s h : ℝ} (hs : s ∈ Icc 0 1) (hh : h ∈ Icc 0 (1/50)) :
    ∃ t ∈ Icc (7/8) 1, drop s t = h := by
  have hc : Continuous (drop s) := by
    unfold drop dirZ
    exact ((smooth_scale.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_id.mul (continuous_id.sub continuous_const))).neg
  apply intermediate_value_Icc' (by norm_num : (7/8:ℝ) ≤ 1) hc.continuousOn
  exact ⟨by rw [(drop_zero s).2]; exact hh.1,hh.2.trans (drop_away hs (t := 7/8) (by norm_num)).le⟩

def cupBand (e : Base) := band 1 1 one_ne_zero e
def capBand (e : Base) := band (-1) 0 (neg_ne_zero.mpr one_ne_zero) e

/-- Coordinates of the planar half-turn taking the cup to the cap. -/
def reflect (p : Space) : Space := (3-p.1,p.2.1,1-p.2.2)

theorem reflect_param (s t : ℝ) : reflect (param 1 1 (s,t)) = param (-1) 0 (s,t) := by
  unfold reflect param
  dsimp only
  congr 2 <;> ring

theorem reflect_reflect (p : Space) : reflect (reflect p) = p := by
  rcases p with ⟨x,y,z⟩
  simp only [reflect, sub_sub_cancel]

theorem mem_cap_iff (e : Base) (p : Space) :
    p ∈ (capBand e).support ↔ reflect p ∈ (cupBand e).support := by
  constructor
  · rintro ⟨⟨s,t⟩,h,rfl⟩
    refine ⟨(s,t),h,?_⟩
    change param 1 1 (s,t) = reflect (param (-1) 0 (s,t))
    rw [← reflect_param,reflect_reflect]
  · rintro ⟨⟨s,t⟩,h,hp⟩
    refine ⟨(s,t),h,?_⟩
    change param 1 1 (s,t) = reflect p at hp
    change param (-1) 0 (s,t) = p
    rw [← reflect_param,hp,reflect_reflect]

theorem cup_height_bounds (dir : Base) {p : Space} (hp : p ∈ (cupBand dir).support) :
    p.2.2 ∈ Icc (7/10) 1 := by
  obtain ⟨⟨s,t⟩,h,rfl⟩ := hp
  have hd := drop_bounds h.1 h.2
  change (1+1*scale (s,t)*dirZ t) ∈ _
  unfold drop at hd
  exact ⟨by linarith [hd.2],by linarith [hd.1]⟩

theorem cup_collar (dir : Base) (p : Space) (hz : p.2.2 ∈ Icc (1-1/50) 1) :
    p ∈ (cupBand dir).support ↔ ∃ i : Fin 2, p ∈ standardInterval i p.2.2 := by
  constructor
  · rintro ⟨⟨s,t⟩,h,rfl⟩
    have hd : drop s t ≤ 1/50 := by
      change 1-1/50 ≤ 1+1*scale (s,t)*dirZ t ∧ _ at hz
      unfold drop
      linarith [hz.1]
    by_cases lo : t ≤ 1/8
    · refine ⟨0,⟨?_,rfl,rfl⟩⟩
      simp only [Fin.val_zero,Nat.cast_zero,zero_add]
      change 3/2+1*scale (s,t)*dirX t ∈ Icc (1-1/10) (1+1/10)
      rw [one_mul,horizontal_lo lo]
      unfold radial
      exact ⟨by linarith [h.1.2],by linarith [h.1.1]⟩
    · have hi : 7/8 ≤ t := by
        by_contra h'
        exact (not_lt.mpr hd) (drop_away h.1 ⟨le_of_not_ge lo,le_of_not_ge h'⟩)
      refine ⟨1,⟨?_,rfl,rfl⟩⟩
      simp only [Fin.val_one,Nat.cast_one]
      change 3/2+1*scale (s,t)*dirX t ∈ Icc ((1:ℝ)+1-1/10) ((1:ℝ)+1+1/10)
      rw [one_mul,horizontal_hi hi]
      unfold radial
      exact ⟨by linarith [h.1.1],by linarith [h.1.2]⟩
  · rcases p with ⟨x,y,z⟩
    rintro ⟨i,⟨hx,rfl,_⟩⟩
    have hz' : 1-z ∈ Icc 0 (1/50) := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    fin_cases i
    · dsimp only at hx
      simp only [Nat.cast_zero,zero_add] at hx
      let s := 5*(3/2-x-2/5)
      have hs : s ∈ Icc 0 1 := ⟨by dsimp [s]; linarith [hx.2],by dsimp [s]; linarith [hx.1]⟩
      obtain ⟨t,ht,he⟩ := exists_lo hs hz'
      refine ⟨(s,t),⟨hs,ht.1,ht.2.trans (by norm_num)⟩,?_⟩
      change (3/2+1*scale (s,t)*dirX t,0,1+1*scale (s,t)*dirZ t) = (x,0,z)
      rw [one_mul,horizontal_lo ht.2]
      unfold drop at he
      apply Prod.ext
      · dsimp only [s,radial]
        ring
      · apply Prod.ext
        · rfl
        · dsimp only
          linarith
    · dsimp only at hx
      simp only [Nat.cast_one] at hx
      let s := 5*(x-3/2-2/5)
      have hs : s ∈ Icc 0 1 := ⟨by dsimp [s]; linarith [hx.1],by dsimp [s]; linarith [hx.2]⟩
      obtain ⟨t,ht,he⟩ := exists_hi hs hz'
      refine ⟨(s,t),⟨hs,le_trans (by norm_num) ht.1,ht.2⟩,?_⟩
      change (3/2+1*scale (s,t)*dirX t,0,1+1*scale (s,t)*dirZ t) = (x,0,z)
      rw [one_mul,horizontal_hi ht.1]
      unfold drop at he
      apply Prod.ext
      · dsimp only [s,radial]
        ring
      · apply Prod.ext
        · rfl
        · dsimp only
          linarith


def wingIndex : Base → Fin 2
  | .bottom => 0
  | .top => 1

theorem cup_base_point (s : ℝ) (e : Base) :
    param 1 1 (s,e.coordinate) = (3/2 + (if e = .bottom then -radial s else radial s),0,1) := by
  have hz : 1+scale (s,e.coordinate)*dirZ e.coordinate = 1 := by
    cases e <;> simp only [Base.coordinate,dirZ,zero_mul,sub_self,mul_zero,add_zero]
  unfold param
  rw [one_mul,hz]
  cases e
  · rw [horizontal_lo (by norm_num [Base.coordinate]),ite_eq_left rfl]
  · rw [horizontal_hi (by norm_num [Base.coordinate]),ite_eq_right (by decide)]

theorem cup_base (dir e : Base) : (cupBand dir).base e = standardInterval (wingIndex e) 1 := by
  ext ⟨x,y,z⟩
  change (∃ s ∈ Icc (0:ℝ) 1, param 1 1 (s,e.coordinate) = (x,y,z)) ↔ _
  cases e <;> simp only [cup_base_point, wingIndex,standardInterval, mem_ofPred_eq,Fin.val_zero,
    Fin.val_one,Nat.cast_zero,Nat.cast_one,ite_true,ite_eq_right (show Base.top ≠ .bottom by decide),
    Prod.mk.injEq,zero_add]
  · constructor
    · rintro ⟨s,hs,rfl,rfl,rfl⟩
      unfold radial
      exact ⟨⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl,rfl⟩
    · rintro ⟨⟨hx,hx'⟩,rfl,rfl⟩
      refine ⟨5*(3/2-x-2/5),⟨by linarith,by linarith⟩,?_,rfl,rfl⟩
      unfold radial
      ring
  · constructor
    · rintro ⟨s,hs,rfl,rfl,rfl⟩
      unfold radial
      exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,rfl,rfl⟩
    · rintro ⟨⟨hx,hx'⟩,rfl,rfl⟩
      refine ⟨5*(x-3/2-2/5),⟨by linarith,by linarith⟩,?_,rfl,rfl⟩
      unfold radial
      ring

theorem reflect_interval (i : Fin 2) (p : Space) (z : ℝ) :
    reflect p ∈ standardInterval i z ↔ p ∈ standardInterval i.rev (1-z) := by
  rcases p with ⟨x,y,h⟩
  fin_cases i <;> norm_num [reflect,standardInterval,Fin.rev] <;> constructor <;>
    rintro ⟨⟨hx,hx'⟩,rfl,hh⟩ <;> exact ⟨⟨by linarith,by linarith⟩,rfl,by linarith⟩

theorem cap_base (dir e : Base) : (capBand dir).base e = standardInterval (wingIndex e).rev 0 := by
  ext p
  have hb : p ∈ (capBand dir).base e ↔ reflect p ∈ (cupBand dir).base e := by
    constructor
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s,hs,?_⟩
      change param 1 1 _ = reflect (param (-1) 0 _)
      rw [← reflect_param,reflect_reflect]
    · rintro ⟨s,hs,hp⟩
      refine ⟨s,hs,?_⟩
      change param 1 1 _ = reflect p at hp
      change param (-1) 0 _ = p
      rw [←reflect_param,hp,reflect_reflect]
  rw [hb,cup_base,reflect_interval,sub_self]

theorem cap_height_bounds (dir : Base) {p : Space} (hp : p ∈ (capBand dir).support) :
    p.2.2 ∈ Icc 0 (3/10) := by
  have h := cup_height_bounds _ ((mem_cap_iff dir p).1 hp)
  change 1 - p.2.2 ∈ Icc (7/10) 1 at h
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem cap_collar (dir : Base) (p : Space) (hz : p.2.2 ∈ Icc 0 (1/50)) :
    p ∈ (capBand dir).support ↔ ∃ i : Fin 2, p ∈ standardInterval i p.2.2 := by
  rw [mem_cap_iff,cup_collar _ _ (show 1-p.2.2 ∈ Icc (1-1/50) 1 from
    ⟨by linarith [hz.2],by linarith [hz.1]⟩)]
  simp_rw [reflect_interval]
  change (∃ i : Fin 2, p ∈ standardInterval i.rev (1-(1-p.2.2))) ↔ _
  rw [sub_sub_cancel]
  constructor
  · exact fun ⟨i,hi⟩ ↦ ⟨i.rev,hi⟩
  · exact fun ⟨i,hi⟩ ↦ ⟨i.rev,by rwa [Fin.rev_rev]⟩

def cupEnds : Fin 1 × Base ≃ Port 0 2 0 (fun q ↦ q.elim0) where
  toFun p := .output (wingIndex p.2)
  invFun
    | .input i => i.elim0
    | .output j => (0,if j = 0 then .bottom else .top)
    | .coupon q _ _ => q.elim0
  left_inv := by rintro ⟨i,e⟩; fin_cases i; cases e <;> rfl
  right_inv := by
    intro p
    cases p with
    | input i => exact i.elim0
    | output i => fin_cases i <;> rfl
    | coupon q => exact q.elim0

def capEnds : Fin 1 × Base ≃ Port 2 0 0 (fun q ↦ q.elim0) where
  toFun p := .input (wingIndex p.2).rev
  invFun
    | .input i => (0,if i = 0 then .top else .bottom)
    | .output j => j.elim0
    | .coupon q _ _ => q.elim0
  left_inv := by rintro ⟨i,e⟩; fin_cases i; cases e <;> rfl
  right_inv := by
    intro p
    cases p with
    | input i => fin_cases i <;> rfl
    | output j => exact j.elim0
    | coupon q => exact q.elim0

abbrev pieces (B : Band) : RibbonPieces where
  bands := 1
  annuli := 0
  coupons := 0
  band _ := B
  annulus := Fin.elim0
  coupon := Fin.elim0

theorem pieces_support (B : Band) : (pieces B).support = B.support := by
  simp only [RibbonPieces.support,pieces,iUnion_const,iUnion_of_empty,union_empty]

/-- Assemble a directed planar bend from its single chart. -/
def planarSurface {k l : ℕ} (f z : ℝ) (hf : f ≠ 0) (dir : Base)
    (ends : Fin 1 × Base ≃ Port k l 0 (fun c ↦ c.elim0))
    (bases : ∀ (b : Fin 1) e, (band f z hf dir).base e =
      match ends (b,e) with
      | .input i => standardInterval i 0
      | .output j => standardInterval j 1
      | .coupon c _ _ => c.elim0)
    (slab : ∀ p ∈ (band f z hf dir).support, p.2.2 ∈ Icc 0 1)
    (lower : ∀ p : Space, p.2.2 ∈ Icc 0 (1/50) →
      (p ∈ (band f z hf dir).support ↔ ∃ i : Fin k, p ∈ standardInterval i p.2.2))
    (upper : ∀ p : Space, p.2.2 ∈ Icc (1-1/50) 1 →
      (p ∈ (band f z hf dir).support ↔ ∃ j : Fin l, p ∈ standardInterval j p.2.2)) :
    RibbonSurface k l where
  toRibbonPieces := pieces (band f z hf dir)
  arity c := c.elim0
  ends := ends
  interval c := c.elim0
  ordered c := c.elim0
  base_eq b e := by
    cases h : ends (b,e) with
    | input i => simpa only [h] using bases b e
    | output i => simpa only [h] using bases b e
    | coupon c => exact c.elim0
  disjoint_bands := fun i j h ↦ (h (Subsingleton.elim (α := Fin 1) i j)).elim
  disjoint_annuli i := i.elim0
  disjoint_coupons i := i.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p hp := slab p (by rwa [pieces_support] at hp)
  smooth_seams p _ := by
    refine ⟨univ,transverseCoord,isOpen_univ,trivial,transverseCoord.contDiff,?_,?_⟩
    · rw [transverseCoord.hasFDerivAt.fderiv]
      intro h
      have h' := DFunLike.congr_fun h (0,1,0)
      norm_num [transverseCoord] at h'
    · rintro _ ⟨_,hp⟩
      rw [pieces_support] at hp
      obtain ⟨_,_,rfl⟩ := hp
      rfl
  orientation := ⟨fun _ ↦ (0,-1,0),continuousOn_const,fun _ _ hp ↦ jacobian_pos hf hp,
    fun a ↦ a.elim0,fun c ↦ c.elim0,fun _ _ _ ↦ by norm_num [orientedVolume]⟩
  collars := ⟨1/50,by norm_num,by norm_num,fun p h ↦ by rw [pieces_support]; exact lower p h,
    fun p h ↦ by rw [pieces_support]; exact upper p h⟩

def cupSurface (dir : Base) : RibbonSurface 0 2 :=
  planarSurface 1 1 one_ne_zero dir cupEnds (fun _ e ↦ cup_base dir e)
    (fun _ hp ↦ ⟨le_trans (by norm_num) (cup_height_bounds dir hp).1,(cup_height_bounds dir hp).2⟩)
    (fun p hz ↦ ⟨fun hp ↦ by linarith [(cup_height_bounds dir hp).1,hz.2],
      fun ⟨i,_⟩ ↦ i.elim0⟩) (cup_collar dir)

def capSurface (dir : Base) : RibbonSurface 2 0 :=
  planarSurface (-1) 0 (neg_ne_zero.mpr one_ne_zero) dir capEnds (fun _ e ↦ cap_base dir e)
    (fun _ hp ↦ ⟨(cap_height_bounds dir hp).1,le_trans (cap_height_bounds dir hp).2 (by norm_num)⟩)
    (cap_collar dir) (fun p hz ↦ ⟨fun hp ↦ by linarith [(cap_height_bounds dir hp).2,hz.1],
      fun ⟨i,_⟩ ↦ i.elim0⟩)


variable {C : Type*} [CategoryTheory.Category C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C]

/-- Signed boundary of the two bends. The cap is the planar half-turn of the cup. -/
def colors (V : C) : Base → List (SignedColor C)
  | .bottom => [.down V,.up V]
  | .top => [.up V,.down V]

/-- The two geometric coevaluations, with the core directed from either end of the cup. -/
def coloredCup (V : C) (dir : Base) : ColoredRibbonTangle C [] (colors V dir) := by
  cases dir with
  | bottom =>
    exact ⟨{ surface := cupSurface .bottom
             bandColor := fun _ ↦ V
             annulusColor := Fin.elim0
             input_colors := fun i ↦ i.elim0
             output_colors := fun j ↦ by change Fin 2 at j; fin_cases j <;> rfl
             couponColor := fun q ↦ q.elim0 },rfl⟩
  | top =>
    exact ⟨{ surface := cupSurface .top
             bandColor := fun _ ↦ V
             annulusColor := Fin.elim0
             input_colors := fun i ↦ i.elim0
             output_colors := fun j ↦ by change Fin 2 at j; fin_cases j <;> rfl
             couponColor := fun q ↦ q.elim0 },rfl⟩

/-- The two geometric evaluations, with the core directed from either end of the cap. -/
def coloredCap (V : C) (dir : Base) : ColoredRibbonTangle C (colors V dir) [] := by
  cases dir with
  | bottom =>
    exact ⟨{ surface := capSurface .bottom
             bandColor := fun _ ↦ V
             annulusColor := Fin.elim0
             input_colors := fun j ↦ by change Fin 2 at j; fin_cases j <;> rfl
             output_colors := fun i ↦ i.elim0
             couponColor := fun q ↦ q.elim0 },rfl⟩
  | top =>
    exact ⟨{ surface := capSurface .top
             bandColor := fun _ ↦ V
             annulusColor := Fin.elim0
             input_colors := fun j ↦ by change Fin 2 at j; fin_cases j <;> rfl
             output_colors := fun i ↦ i.elim0
             couponColor := fun q ↦ q.elim0 },rfl⟩


end

end Turaev94.RibbonGraphs.Bend
