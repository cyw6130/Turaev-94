/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.BlackboardParallels
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Comparing the angular coordinates of two embedded annular circles

A regular spatial circle admits a smooth angular change of coordinates on its
image, including when its planar picture is singular. Apply this at either
boundary of an annular chart.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Real Function Topology Filter
open scoped ContDiff

/-- An embedded loop in radian coordinates, regular as a curve in space. -/
structure RegularSpatialLoop where
  curve : ℝ → Space
  smooth : ContDiff ℝ ∞ curve
  periodic : Periodic curve (2*π)
  regular : ∀ t, deriv curve t ≠ 0
  embedded : InjOn curve (Ico 0 (2*π))

namespace RegularSpatialLoop

variable (L : RegularSpatialLoop)

private noncomputable def circleCurve : Real.Angle → Space := (L.periodic).lift

private theorem circleCurve_coe (t : ℝ) : L.circleCurve t = L.curve t :=
  (L.periodic).lift_coe t

private theorem circleCurve_embedding : IsEmbedding (L.circleCurve) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have hc : Continuous (L.circleCurve) := continuous_quot_lift _ (L.smooth).continuous
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro x y he
  let rep := AddCircle.equivIco (2 * Real.pi) 0
  have angle (a : Real.Angle) : ((rep a).val : Real.Angle) = a := AddCircle.coe_equivIco
  have mem (a : Real.Angle) : (rep a).val ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [zero_add] using (rep a).property
  have eq : L.curve (rep x).val = L.curve (rep y).val := by
    rwa [← circleCurve_coe, ← circleCurve_coe, angle, angle]
  have h := congrArg (fun t : ℝ ↦ (t : Real.Angle)) (L.embedded (mem x) (mem y) eq)
  exact (angle x).symm.trans (h.trans (angle y))

private theorem range_circleCurve : range (L.circleCurve) = range (L.curve) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩

/-- A smooth angular coordinate on a spatial neighborhood of a point of the
loop. Its lift agrees modulo a full turn for every visit to this neighborhood. -/
theorem exists_local_angle (t : ℝ) :
    ∃ (U : Set Space) (θ : Space → ℝ), IsOpen U ∧ L.curve t ∈ U ∧ ContDiffOn ℝ ∞ θ U ∧
      ∀ s, L.curve s ∈ U → ((θ (L.curve s) : ℝ) : Real.Angle) = s := by
  have hn := norm_ne_zero_iff.mpr (L.regular t)
  obtain ⟨p,_,val⟩ := exists_dual_vector ℝ _ hn
  let f := p ∘ L.curve
  have hf : ContDiff ℝ ∞ f := p.contDiff.comp L.smooth
  have ht : deriv f t ≠ 0 := by
    rw [(p.hasFDerivAt.comp_hasDerivAt _ ((L.smooth.differentiable (by decide) _).hasDerivAt)).deriv,val]
    exact hn
  have de := ((hf.differentiable (by decide) t).hasDerivAt).hasFDerivAt_equiv ht
  let e := hf.contDiffAt.toOpenPartialHomeomorph f de (by simp)
  let V := e.source ∩ {s | deriv f s ≠ 0}
  have op : IsOpen V := e.open_source.inter <| isOpen_ne_fun
    (contDiff_infty_iff_deriv.mp hf).2.continuous continuous_const
  have inside : t ∈ V := ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source de (by simp),ht⟩
  obtain ⟨U,hU,pre⟩ := L.circleCurve_embedding.isInducing.isOpen_iff.mp
    ((AddCircle.isLocalHomeomorph_coe (2*π)).isOpenMap _ op)
  have hit : L.curve t ∈ U := by
    change (t : Real.Angle) ∈ L.circleCurve ⁻¹' U
    rw [pre]
    exact ⟨t,inside,rfl⟩
  let W := p ⁻¹' (e '' V)
  have hW : IsOpen W := (e.isOpen_image_of_subset_source op inter_subset_left).preimage p.continuous
  refine ⟨U ∩ W,e.symm ∘ p,hU.inter hW,⟨hit,t,inside,rfl⟩,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,eq⟩ := hx.2
    have inv : e.symm (p x) = a := eq ▸ e.left_inv ha.1
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.comp x _ p.contDiff.contDiffAt
    apply e.contDiffAt_symm_deriv (f₀' := deriv f a) ha.2 (eq ▸ e.map_source ha.1)
    · rw [inv]
      exact (hf.differentiable (by simp) a).hasDerivAt
    · exact hf.contDiffAt
  · intro s hs
    have h : (s : Real.Angle) ∈ L.circleCurve ⁻¹' U := hs.1
    rw [pre] at h
    obtain ⟨a,ha,eq⟩ := h
    have val : L.curve a = L.curve s := congrArg L.circleCurve eq
    change ((e.symm (p (L.curve s)) : ℝ) : Real.Angle) = s
    rw [← val,show e.symm (p (L.curve a)) = a from e.left_inv ha.1]
    exact eq

variable (M : RegularSpatialLoop)

private theorem exists_continuous_angle (hr : range (L.curve) = range (M.curve)) :
    ∃ f : C(ℝ, ℝ), (∀ t, M.curve (f t) = L.curve t) ∧
      ∀ x y : ℝ, ((f x : Real.Angle) = (f y : Real.Angle)) ↔ (x : Real.Angle) = y := by
  let a := (L.circleCurve_embedding).toHomeomorph
  let b := (M.circleCurve_embedding).toHomeomorph
  have h := (L.range_circleCurve).trans (hr.trans (M.range_circleCurve).symm)
  let e := (a.trans (Homeomorph.setCongr h)).trans b.symm
  have point (t : Real.Angle) : M.circleCurve (e t) = L.circleCurve t := by
    exact congrArg Subtype.val (b.apply_symm_apply _)
  let base : C(ℝ, Real.Angle) := ⟨fun t ↦ e t, e.continuous.comp (AddCircle.continuous_mk' _)⟩
  obtain ⟨t₀,ht⟩ := QuotientAddGroup.mk_surjective (base 0)
  obtain ⟨f,⟨_,hf⟩,_⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    base 0 t₀ ht
  have lift (t : ℝ) : (f t : Real.Angle) = e t := congrFun hf t
  exact ⟨f, fun t ↦ (congrArg (M.circleCurve) (lift t)).trans (point t),
    fun x y ↦ by rw [lift, lift, e.injective.eq_iff]⟩

/-- Recover smoothness of a continuous real parameter using a regular scalar coordinate. -/
theorem contDiffAt_of_coordinate {u v f : ℝ → ℝ} {x : ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hf : Continuous f)
    (h : ∀ t, v (f t) = u t) (hd : deriv v (f x) ≠ 0) : ContDiffAt ℝ ∞ f x := by
  have d := (hv.differentiable (by decide) (f x)).hasDerivAt
  have d' := d.hasFDerivAt_equiv hd
  let inv := hv.contDiffAt.localInverse d' (by simp)
  have hi : ContDiffAt ℝ ∞ inv (v (f x)) := hv.contDiffAt.to_localInverse d' (by simp)
  rw [h] at hi
  apply (hi.comp x hu.contDiffAt).congr_of_eventuallyEq
  have hl : ∀ᶠ y in 𝓝 (f x), inv (v y) = y :=
    (hv.contDiffAt.hasStrictFDerivAt d' (by simp)).eventually_left_inverse
  filter_upwards [hf.continuousAt.eventually hl] with t ht
  exact (h t ▸ ht).symm

private theorem smooth_angle {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ t, M.curve (f t) = L.curve t) : ContDiff ℝ ∞ f ∧ ∀ t, deriv f t ≠ 0 := by
  have smooth : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x ↦ by
    have hn := norm_ne_zero_iff.mpr (M.regular (f x))
    obtain ⟨p,_,value⟩ := exists_dual_vector ℝ _ hn
    apply contDiffAt_of_coordinate (p.contDiff.comp L.smooth)
      (p.contDiff.comp M.smooth) hc (fun t ↦ congrArg p (h t))
    rw [(p.hasFDerivAt.comp_hasDerivAt _ ((M.smooth.differentiable (by decide) _).hasDerivAt)).deriv,value]
    exact hn
  refine ⟨smooth,fun t ht ↦ L.regular t ?_⟩
  have hh := (((M.smooth.differentiable (by decide) _).hasDerivAt).scomp t
    ((smooth.differentiable (by decide) t).hasDerivAt)).deriv
  rw [show M.curve ∘ f = L.curve from funext h,ht,zero_smul] at hh
  exact hh

private theorem degree_one_of_increasing {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f)
    (ang : ∀ x y : ℝ, ((f x : Real.Angle) = (f y : Real.Angle)) ↔ (x : Real.Angle) = y)
    (x : ℝ) : f (x + 2 * Real.pi) = f x + 2 * Real.pi := by
  have hp := Real.two_pi_pos
  have hx : x < x + 2 * Real.pi := lt_add_of_pos_right x hp
  have mod_eq (r : ℝ) : ((r + 2 * Real.pi : ℝ) : Real.Angle) = r := by simp
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp ((ang _ _).2 (mod_eq x))
  have hpos : (0 : ℝ) < k := pos_of_mul_pos_right (hk ▸ sub_pos.mpr (hm hx)) hp.le
  have hone : (1 : ℤ) ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr (show (0 : ℤ) < k by exact_mod_cast hpos))
  by_contra hn
  have hlt : f x + 2 * Real.pi < f (x + 2 * Real.pi) := by
    have hle := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ k by exact_mod_cast hone) hp.le
    exact lt_of_le_of_ne (by linarith) (Ne.symm hn)
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo hx.le hc.continuousOn
    (show f x + 2 * Real.pi ∈ Ioo (f x) (f (x + 2 * Real.pi)) from ⟨by linarith,hlt⟩)
  have hmod := (ang y x).mp (he ▸ mod_eq (f x))
  obtain ⟨l,hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hmod
  have h₁ : (0 : ℝ) < l := pos_of_mul_pos_right (hl ▸ sub_pos.mpr hy.1) hp.le
  have h₂ : (l : ℝ) < 1 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith [hy.2]
  have : (l : ℤ) < 1 := by exact_mod_cast h₂
  have : (0 : ℤ) < l := by exact_mod_cast h₁
  omega

/-- Two parametrizations of the same embedded component differ by an optional
orientation reversal and a smooth degree-one angular reparametrization. -/
theorem exists_reparametrization_of_range_eq (hr : range (L.curve) = range (M.curve)) :
    ∃ (rev : Bool) (r : AngularReparametrization), ∀ t,
      M.curve (if rev then -(r.angle t) else r.angle t) = L.curve t := by
  obtain ⟨f,hf,ang⟩ := L.exists_continuous_angle M hr
  obtain ⟨smooth,hn⟩ := L.smooth_angle M f.continuous hf
  have hd := ((contDiff_infty_iff_deriv.mp smooth).2).continuous
  have nozero (a b : ℝ) (ha : deriv f a < 0) (hb : 0 < deriv f b) : False := by
    obtain ⟨z,hz⟩ := intermediate_value_univ a b hd ⟨ha.le,hb.le⟩
    exact hn _ hz
  by_cases pos : ∀ x, 0 < deriv f x
  · exact ⟨false, ⟨f,smooth,pos,degree_one_of_increasing f.continuous (strictMono_of_deriv_pos pos) ang⟩, hf⟩
  · obtain ⟨z,hz⟩ := not_forall.mp pos
    have neg (t : ℝ) : deriv f t < 0 := lt_of_le_of_ne (le_of_not_gt fun ht ↦
      nozero z t (lt_of_le_of_ne (le_of_not_gt hz) (hn z)) ht) (hn t)
    have pos' (x : ℝ) : 0 < deriv (fun t ↦ -f t) x := by simpa using neg x
    have ang' (x y : ℝ) : (((-f x : ℝ) : Real.Angle) = ((-f y : ℝ) : Real.Angle)) ↔
        (x : Real.Angle) = y := by simpa only [Real.Angle.coe_neg, neg_inj] using ang x y
    refine ⟨true, ⟨fun t ↦ -f t,smooth.neg,pos',degree_one_of_increasing f.continuous.neg
      (strictMono_of_deriv_pos pos') ang'⟩, fun t ↦ ?_⟩
    simpa only [↓reduceIte, neg_neg] using hf t

end RegularSpatialLoop

/-- The angular curve of any radial level is a regular embedded spatial loop. -/
noncomputable def _root_.Turaev94.RibbonGraphs.Annulus.regularSpatialLoop
    (A : Annulus) (r : Icc (0 : ℝ) 1) : RegularSpatialLoop where
  curve := A.radianCircle r
  smooth := A.smooth.comp ((contDiff_id.div_const _).prodMk contDiff_const)
  periodic := A.periodic_radianCircle r
  embedded := by
    intro x hx y hy he
    have mem (t : ℝ) (ht : t ∈ Ico 0 (2*π)) : (t/(2*π),r.val) ∈ Ico (0 : ℝ) 1 ×ˢ Icc 0 1 :=
      ⟨⟨div_nonneg ht.1 two_pi_pos.le,(div_lt_one two_pi_pos).mpr ht.2⟩,r.property⟩
    apply (div_left_inj' two_pi_pos.ne').mp
    exact congrArg Prod.fst (A.embedding (mem x hx) (mem y hy) he)
  regular t := by
    have pd : Periodic (deriv (A.radianCircle r)) (2*π) := fun u ↦ by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → Space ↦ deriv f u) (funext (A.periodic_radianCircle r))
    obtain ⟨u,hu,he⟩ := pd.exists_mem_Ico₀ two_pi_pos t
    rw [he]
    let p := (u/(2*π),r.val)
    have hp : p ∈ unitSquare :=
      ⟨⟨div_nonneg hu.1 two_pi_pos.le,((div_lt_one two_pi_pos).mpr hu.2).le⟩,r.property⟩
    have hd := ((A.smooth.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt u
      (((hasDerivAt_id u).div_const (2*π)).prodMk (hasDerivAt_const u r.val))).deriv
    change deriv (A.radianCircle r) u = fderiv ℝ A.param p (1/(2*π),0) at hd
    rw [hd]
    intro h
    have hv := A.immersion p hp (h.trans (map_zero _).symm)
    exact (one_div_ne_zero two_pi_pos.ne') (congrArg Prod.fst hv)

end Turaev94.KirbyCalculus
