/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Reparametrizing surgery components with the same image

Each component embeds its angular circle in space. Equal component images give
a homeomorphism of the parameter circles. Its lift is smooth because a regular
planar coordinate provides a smooth local inverse. Its derivative has constant
sign, and a single traversal changes the lifted angle by exactly one turn.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Function RibbonGraphs Set Topology Filter
open scoped ContDiff

namespace FramedLinkDiagram

variable {m n : ℕ} (L : FramedLinkDiagram m) (i : Fin m)

private noncomputable def circleCurve : Real.Angle → Space := (L.periodic_curve i).lift

private theorem circleCurve_coe (t : ℝ) : L.circleCurve i t = L.curve i t :=
  (L.periodic_curve i).lift_coe t

private theorem circleCurve_embedding : IsEmbedding (L.circleCurve i) := by
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have hc : Continuous (L.circleCurve i) := continuous_quot_lift _ (L.contDiff_curve i).continuous
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro x y he
  let rep := AddCircle.equivIco (2 * Real.pi) 0
  have angle (a : Real.Angle) : ((rep a).val : Real.Angle) = a := AddCircle.coe_equivIco
  have mem (a : Real.Angle) : (rep a).val ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    simpa only [zero_add] using (rep a).property
  have eq : L.lifted (i,⟨_,mem x⟩) = L.lifted (i,⟨_,mem y⟩) := by
    change L.curve i (rep x).val = L.curve i (rep y).val
    rwa [← circleCurve_coe, ← circleCurve_coe, angle, angle]
  have h := congrArg (fun p : LinkParameter m ↦ (p.2.val : Real.Angle)) (L.embedded eq)
  exact (angle x).symm.trans (h.trans (angle y))

private theorem range_circleCurve : range (L.circleCurve i) = range (L.curve i) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,rfl⟩

variable (M : FramedLinkDiagram n) (j : Fin n)

private theorem exists_continuous_angle (hr : range (L.curve i) = range (M.curve j)) :
    ∃ f : C(ℝ, ℝ), (∀ t, M.curve j (f t) = L.curve i t) ∧
      ∀ x y : ℝ, ((f x : Real.Angle) = (f y : Real.Angle)) ↔ (x : Real.Angle) = y := by
  let a := (L.circleCurve_embedding i).toHomeomorph
  let b := (M.circleCurve_embedding j).toHomeomorph
  have h := (L.range_circleCurve i).trans (hr.trans (M.range_circleCurve j).symm)
  let e := (a.trans (Homeomorph.setCongr h)).trans b.symm
  have point (t : Real.Angle) : M.circleCurve j (e t) = L.circleCurve i t := by
    exact congrArg Subtype.val (b.apply_symm_apply _)
  let base : C(ℝ, Real.Angle) := ⟨fun t ↦ e t, e.continuous.comp (AddCircle.continuous_mk' _)⟩
  obtain ⟨t₀,ht⟩ := QuotientAddGroup.mk_surjective (base 0)
  obtain ⟨f,⟨_,hf⟩,_⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    base 0 t₀ ht
  have lift (t : ℝ) : (f t : Real.Angle) = e t := congrFun hf t
  exact ⟨f, fun t ↦ (congrArg (M.circleCurve j) (lift t)).trans (point t),
    fun x y ↦ by rw [lift, lift, e.injective.eq_iff]⟩

private theorem contDiffAt_of_coordinate {u v f : ℝ → ℝ} {x : ℝ}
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
    (h : ∀ t, M.curve j (f t) = L.curve i t) : ContDiff ℝ ∞ f ∧ ∀ t, deriv f t ≠ 0 := by
  have proj (t : ℝ) : M.plane j (f t) = L.plane i t :=
    Complex.ext (congrArg Prod.fst (h t)) (congrArg (fun p : Space ↦ p.2.2) (h t))
  have smooth : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x ↦ by
    have derivM := ((M.smooth_plane j).differentiable (by decide) (f x)).hasDerivAt
    have coord (p : ℂ →L[ℝ] ℝ) (hp : p (deriv (M.plane j) (f x)) ≠ 0) : ContDiffAt ℝ ∞ f x := by
      apply contDiffAt_of_coordinate (p.contDiff.comp (L.smooth_plane i))
        (p.contDiff.comp (M.smooth_plane j)) hc (fun t ↦ congrArg p (proj t))
      rwa [(p.hasFDerivAt.comp_hasDerivAt (f x) derivM).deriv]
    by_cases hr : (deriv (M.plane j) (f x)).re = 0
    · exact coord Complex.imCLM fun hi ↦ M.regular j (f x) (Complex.ext hr hi)
    · exact coord Complex.reCLM hr
  refine ⟨smooth, fun t ht ↦ L.regular i t ?_⟩
  have hh := (((M.smooth_plane j).differentiable (by decide) (f t)).hasDerivAt.scomp t
    ((smooth.differentiable (by decide) t).hasDerivAt)).deriv
  rw [show M.plane j ∘ f = L.plane i from funext proj, ht, zero_smul] at hh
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
theorem exists_reparametrization_of_range_eq (hr : range (L.curve i) = range (M.curve j)) :
    ∃ (rev : Bool) (r : AngularReparametrization), ∀ t,
      M.curve j (if rev then -(r.angle t) else r.angle t) = L.curve i t := by
  obtain ⟨f,hf,ang⟩ := L.exists_continuous_angle i M j hr
  obtain ⟨smooth,hn⟩ := L.smooth_angle i M j f.continuous hf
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

end FramedLinkDiagram

/-- The image equalities in an unoriented presentation give independent orientation
choices and smooth positive reparametrizations, with the given absolute framings. -/
theorem SameUnorientedPresentation.exists_reparametrizations {C : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] {m : ℕ} {P Q : SurgeryPair C m}
    (h : SameUnorientedPresentation P Q) :
    ∃ (labels : Fin m ≃ Fin m) (rev : Fin m → Bool) (r : Fin m → AngularReparametrization),
      ∀ i, P.link.framing i = Q.link.framing (labels i) ∧ ∀ t,
        Q.link.curve (labels i) (if rev i then -((r i).angle t) else (r i).angle t) =
          P.link.curve i t := by
  obtain ⟨_,labels,hl⟩ := h
  choose rev r hcurve using fun i ↦
    P.link.exists_reparametrization_of_range_eq i Q.link (labels i) (hl i).1
  exact ⟨labels,rev,r,fun i ↦ ⟨(hl i).2,hcurve i⟩⟩

end Turaev94.KirbyCalculus
