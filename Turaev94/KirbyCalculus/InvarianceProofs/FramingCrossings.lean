/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Int.Interval

/-!
# The crossing correction from rotating the ribbon direction

Compare a component with the lower radial push-off in its framed strip. At a
common angle the core is above the push-off precisely when the rotating
direction points toward the viewer. Its sine then equals one. Each such
crossing has sign equal to the sign of the number of turns, in the
overpass-first convention of the diagram.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.LinkProjection

open RibbonGraphs Set Real
open scoped ContDiff

variable {m : ℕ} (L : LinkProjection m) (i : Fin m)

/-- The radial push-off in radians, with the same angular parameter as the link. -/
noncomputable def pushOff (k : ℤ) (d θ : ℝ) : Space :=
  L.curve i θ + d • L.ribbonDirection i k θ

theorem pushOff_eq_ribbonStrip (k : ℤ) (d s : ℝ) :
    L.pushOff i k d (2*π*s) = L.ribbonStrip i k (s,d) := rfl

private def planar (v : Space) : ℂ := ⟨v.1,v.2.2⟩

private noncomputable def shadow (k : ℤ) (d θ : ℝ) : ℂ :=
  L.plane i θ + ((d * cos (k*θ)) : ℝ) • (Complex.I * deriv (L.plane i) θ)

private theorem planar_pushOff (k : ℤ) (d θ : ℝ) :
    planar (L.pushOff i k d θ) = L.shadow i k d θ := by
  apply Complex.ext <;>
    simp only [planar,pushOff,shadow,ribbonDirection,curve,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,zero_mul,one_mul,zero_add,zero_sub] <;> ring

/-- These are the overcrossings of the core above its parallel in which the two
parameters agree. Other mixed crossings can have distinct angular parameters. -/
def IsDiagonalOvercrossing (k : ℤ) (d θ : ℝ) : Prop :=
  picture (L.curve i θ) = picture (L.pushOff i k d θ) ∧
    (L.curve i θ).2.1 < (L.pushOff i k d θ).2.1

theorem isDiagonalOvercrossing_iff (k : ℤ) {d : ℝ} (hd : d < 0) (θ : ℝ) :
    L.IsDiagonalOvercrossing i k d θ ↔ sin (k*θ) = 1 := by
  have eq : picture (L.curve i θ) = picture (L.pushOff i k d θ) ↔ L.plane i θ = L.shadow i k d θ :=
    (Prod.ext_iff.trans (Complex.ext_iff (z := planar (L.curve i θ))
      (w := planar (L.pushOff i k d θ))).symm).trans (by rw [planar_pushOff]; rfl)
  have pic : L.plane i θ = L.shadow i k d θ ↔ cos (k*θ) = 0 := by
    rw [shadow,eq_comm,add_eq_left,smul_eq_zero]
    simp [hd.ne,L.regular]
  have depth : (L.curve i θ).2.1 < (L.pushOff i k d θ).2.1 ↔ 0 < sin (k*θ) := by
    change _ < (L.curve i θ).2.1 + d * -sin (k*θ) ↔ _
    rw [lt_add_iff_pos_right,show d * -sin (k*θ) = -d * sin (k*θ) by ring, mul_pos_iff_of_pos_left (neg_pos.mpr hd)]
  rw [IsDiagonalOvercrossing,eq,pic,depth,cos_eq_zero_iff_sin_eq]
  constructor
  · rintro ⟨h|h,hpos⟩
    · exact h
    · linarith
  · intro h
    simp [h]

private theorem tangent_shadow (k : ℤ) (d θ : ℝ) (hs : sin (k*θ) = 1) :
    deriv (L.shadow i k d) θ =
      deriv (L.plane i) θ + (-d * k) • (Complex.I * deriv (L.plane i) θ) := by
  have phase := (hasDerivAt_id θ).const_mul (k : ℝ)
  have rot := ((Real.hasDerivAt_cos _).comp θ phase).const_mul d
  have regular := (((contDiff_infty_iff_deriv.mp (L.smooth_plane i)).2).differentiable
    (by simp) θ).hasDerivAt.const_mul Complex.I
  have tangent := (((L.smooth_plane i).differentiable (by simp) θ).hasDerivAt.add
    (rot.smul regular)).deriv
  change deriv (L.shadow i k d) θ = _ at tangent
  rw [tangent]
  simp only [Function.comp_apply,id_eq,hs,cos_eq_zero_iff_sin_eq.mpr (Or.inl hs),mul_zero,zero_smul,
    zero_add,mul_one,neg_one_mul]
  congr 2
  ring

/-- At each diagonal overcrossing the overpass-first projected area determinant
is −d k times the squared speed of the planar core. -/
theorem pictureArea_pushOff_of_isDiagonalOvercrossing (k : ℤ) {d θ : ℝ} (hd : d < 0)
    (h : L.IsDiagonalOvercrossing i k d θ) :
    pictureArea (deriv (picture ∘ L.curve i) θ) (deriv (picture ∘ L.pushOff i k d) θ) =
      (-d * k) * Complex.normSq (deriv (L.plane i) θ) := by
  have differentiable : DifferentiableAt ℝ (L.shadow i k d) θ := by
    have hp := (L.smooth_plane i).differentiable (by simp)
    have ht := ((contDiff_infty_iff_deriv.mp (L.smooth_plane i)).2).differentiable (by simp)
    unfold shadow
    fun_prop
  have dPicture {f : ℝ → Space} {g : ℝ → ℂ} (hg : DifferentiableAt ℝ g θ)
      (hfg : ∀ t, planar (f t) = g t) :
      deriv (picture ∘ f) θ = ((deriv g θ).re,(deriv g θ).im) := by
    have curveEq : picture ∘ f = fun t ↦ ((g t).re,(g t).im) := funext fun t ↦
      Prod.ext (congrArg Complex.re (hfg t)) (congrArg Complex.im (hfg t))
    rw [curveEq]
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hg.hasDerivAt).prodMk
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hg.hasDerivAt)).deriv
  rw [dPicture ((L.smooth_plane i).differentiable (by simp) θ) (fun _ ↦ rfl),
    dPicture differentiable (L.planar_pushOff i k d),
    L.tangent_shadow i k d θ ((L.isDiagonalOvercrossing_iff i k hd θ).mp h)]
  simp [pictureArea,Complex.normSq_apply,Complex.real_smul]
  ring

private theorem quarter_mem {k n : ℤ} (hk : k ≠ 0) :
    ((n : ℝ) + 1/4) / k ∈ Ico (0 : ℝ) 1 ↔ n ∈ Finset.Ico (min 0 k) (max 0 k) := by
  have lb (a b : ℤ) : (a : ℝ) ≤ b + 1/4 ↔ a ≤ b := by
    constructor
    · contrapose!
      intro h
      have : (b : ℝ) + 1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
      linarith
    · intro h
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith
  have lt (a b : ℤ) : (a : ℝ) < b + 1/4 ↔ a ≤ b := by
    constructor
    · exact fun h ↦ (lb a b).mp h.le
    · intro h
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith
  rcases lt_or_gt_of_ne hk with hn | hp
  · have h : (k : ℝ) < 0 := by exact_mod_cast hn
    rw [mem_Ico,Finset.mem_Ico,min_eq_right hn.le,max_eq_left hn.le,
      le_div_iff_of_neg h,zero_mul,div_lt_one_of_neg h,lt]
    have ne := not_congr (lt 0 n)
    simpa only [Int.cast_zero,not_lt,not_le] using
      (show ((n : ℝ)+1/4 ≤ 0 ∧ k ≤ n) ↔ k ≤ n ∧ n < 0 by
        rw [show (n : ℝ)+1/4 ≤ 0 ↔ n < 0 by simpa using ne]
        exact and_comm)
  · have h : 0 < (k : ℝ) := by exact_mod_cast hp
    rw [mem_Ico,Finset.mem_Ico,min_eq_left hp.le,max_eq_right hp.le,
      le_div_iff₀ h,zero_mul,div_lt_one h]
    exact and_congr (by simpa using lb 0 n) (by simpa using not_congr (lb k n))

/-- The signed contributions of all equal-parameter overcrossings of the lower
push-off add exactly the prescribed number of turns. This includes negative
turns and the untwisted strip. Angles use the half-open fundamental interval. -/
theorem exists_diagonalOvercrossings_sum_eq (k : ℤ) {d : ℝ} (hd : d < 0) :
    ∃ S : Finset ℝ, (∀ θ, θ ∈ S ↔ θ ∈ Ico 0 (2*π) ∧ L.IsDiagonalOvercrossing i k d θ) ∧
      ∑ θ ∈ S, (if 0 < pictureArea (deriv (picture ∘ L.curve i) θ)
        (deriv (picture ∘ L.pushOff i k d) θ) then (1 : ℤ) else -1) = k := by
  classical
  by_cases hk : k = 0
  · subst k
    refine ⟨∅,fun θ ↦ ?_,by simp⟩
    simp [L.isDiagonalOvercrossing_iff i 0 hd]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  let N := Finset.Ico (min 0 k) (max 0 k)
  let angle (n : ℤ) := (2*π) * (((n : ℝ)+1/4)/k)
  have root (n : ℤ) : π/2 + n*(2*π) = k * angle n := by
    dsimp [angle]
    field_simp
    ring
  have bounds (n : ℤ) : angle n ∈ Ico 0 (2*π) ↔ n ∈ N := by
    have pos := Real.two_pi_pos
    change 0 ≤ _ * _ ∧ _ * _ < 2*π ↔ _
    rw [mul_nonneg_iff_of_pos_left pos, mul_lt_iff_lt_one_right pos]
    exact quarter_mem hk
  have inj : Function.Injective angle := by
    intro a b e
    have he := (root a).trans ((congrArg ((k : ℝ) * ·) e).trans (root b).symm)
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' (add_left_cancel he)
  let S := N.image angle
  have mem (θ : ℝ) : θ ∈ S ↔ θ ∈ Ico 0 (2*π) ∧ L.IsDiagonalOvercrossing i k d θ := by
    rw [L.isDiagonalOvercrossing_iff i k hd,Real.sin_eq_one_iff]
    constructor
    · rintro h
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(bounds n).mpr hn,n,root n⟩
    · rintro ⟨hθ,n,he⟩
      have eq : angle n = θ := mul_left_cancel₀ hk' ((root n).symm.trans he)
      exact Finset.mem_image.mpr ⟨n,(bounds n).mp (eq.symm ▸ hθ),eq⟩
  refine ⟨S,mem,?_⟩
  have sign (θ) (hθ : θ ∈ S) : 0 < pictureArea (deriv (picture ∘ L.curve i) θ)
      (deriv (picture ∘ L.pushOff i k d) θ) ↔ 0 < k := by
    rw [L.pictureArea_pushOff_of_isDiagonalOvercrossing i k hd ((mem θ).mp hθ).2,
      mul_pos_iff_of_pos_right (Complex.normSq_pos.mpr (L.regular i θ)),
      mul_pos_iff_of_pos_left (neg_pos.mpr hd)]
    exact_mod_cast Iff.rfl
  calc
    _ = ∑ _θ ∈ S, (if 0 < k then (1 : ℤ) else -1) := Finset.sum_congr rfl fun θ hθ ↦ by
      simp only [sign θ hθ]
    _ = k := by
      rw [Finset.sum_const,show S = N.image angle from rfl,Finset.card_image_of_injective _ inj,nsmul_eq_mul,
        show N = Finset.Ico (min 0 k) (max 0 k) from rfl,Int.card_Ico_of_le _ _ ((min_le_left 0 k).trans (le_max_left 0 k))]
      rcases lt_or_gt_of_ne hk with h | h <;> simp [h,h.le,h.not_gt]

end Turaev94.KirbyCalculus.LinkProjection
