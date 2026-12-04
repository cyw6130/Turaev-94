/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Double points of the linear homotopy inserting a full twist

Interpolate each original core to its rotated copy. A point outside the
cylinder is fixed, while at a common interior height the interpolation
multiplies every horizontal difference by the same complex number. This
number vanishes exactly halfway through the homotopy at a half-turn height.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real

private def mix (t : ℝ) (p q : Space) : Space := (1-t) • p + t • q

private theorem mix_self (t : ℝ) (p : Space) : mix t p p = p := by
  rw [mix,← add_smul,sub_add_cancel,one_smul]

private theorem TwistCylinder.mix_mem_window_iff (U : TwistCylinder) {p q : Space}
    (h : U.replaces p q) {t : ℝ} (ht : t ∈ Icc 0 1) : mix t p q ∈ U.window ↔ p ∈ U.window := by
  by_cases hp : p ∈ U.window
  · have hq : q ∈ U.window := by rw [h.1 hp]; exact ⟨(U.norm_displacement_rotate p).trans_le hp.1,hp.2⟩
    exact iff_of_true (U.convex_window hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)) hp
  · rw [h.2 hp,mix_self]

private theorem TwistCylinder.mix_height (U : TwistCylinder) {p q : Space} (h : U.replaces p q) (t : ℝ) :
    (mix t p q).2.2 = p.2.2 := by
  by_cases hw : p ∈ U.window
  · rw [h.1 hw]
    change (1-t)*p.2.2+t*p.2.2 = _
    ring
  · rw [h.2 hw,mix_self]

private theorem TwistCylinder.mix_displacement (U : TwistCylinder) {p q : Space}
    (h : U.replaces p q) (hp : p ∈ U.window) (t : ℝ) :
    U.displacement (mix t p q) = (1-t+t*circleMap 0 1 (U.angle p.2.2))*U.displacement p := by
  rw [h.1 hp]
  apply Complex.ext <;> simp [mix,TwistCylinder.displacement,TwistCylinder.rotate] <;> ring

private theorem TwistCylinder.factor_zero_iff (U : TwistCylinder) {z t : ℝ}
    (hz : z ∈ Icc U.bottom U.top) (ht : t ∈ Icc 0 1) :
    (1-t+t*circleMap 0 1 (U.angle z) : ℂ) = 0 ↔ t = 1/2 ∧ U.angle z = π := by
  constructor
  · intro zero
    have eq : (t:ℂ)*circleMap 0 1 (U.angle z) = -(1-t) := by linear_combination zero
    have norm := congrArg norm eq
    rw [norm_mul,norm_circleMap_zero,abs_one,mul_one,norm_neg,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at norm
    have half : t = 1/2 := by linarith
    have co := congrArg Complex.re eq
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      circleMap_zero_re,one_mul,Complex.neg_re,Complex.sub_re,Complex.one_re] at co
    have hc : cos (U.angle z) = -1 := by rw [half] at co; linarith
    obtain ⟨k,hk⟩ := Real.cos_eq_neg_one_iff.mp hc
    have low := (U.below _ le_rfl).symm.trans_le (U.monotone hz.1)
    have high := (U.monotone hz.2).trans_eq (U.above _ le_rfl)
    have k0 : (k:ℝ) = 0 := by
      rcases lt_trichotomy k 0 with neg | eq | pos
      · have neg' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [pi_pos,mul_le_mul_of_nonneg_right neg' pi_pos.le]
      · exact_mod_cast eq
      · have pos' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith [pi_pos,mul_le_mul_of_nonneg_right pos' pi_pos.le]
    exact ⟨half,by simpa [k0] using hk.symm⟩
  · rintro ⟨rfl,eq⟩
    rw [eq]
    have e : circleMap 0 1 π = -1 := by apply Complex.ext <;> simp [circleMap_zero_re,circleMap_zero_im]
    rw [e]
    push_cast
    ring

private theorem TwistCylinder.mix_eq_iff (U : TwistCylinder) {a a' b b' : Space}
    (ha : U.replaces a a') (hb : U.replaces b b') (apart : a ≠ b) {t : ℝ} (ht : t ∈ Icc 0 1) :
    mix t a a' = mix t b b' ↔ a ∈ U.window ∧ b ∈ U.window ∧ a.2.2 = b.2.2 ∧
      t = 1/2 ∧ U.angle a.2.2 = π := by
  have coords {x y : Space} (hs : U.displacement x = U.displacement y) (hz : x.2.2 = y.2.2) : x = y := by
    have e := sub_left_injective hs
    exact Prod.ext (congrArg Complex.re e) (Prod.ext (congrArg Complex.im e) hz)
  change mix t a a' = mix t b b' ↔ _
  constructor
  · intro e
    have same := (U.mix_mem_window_iff ha ht).symm.trans (e ▸ U.mix_mem_window_iff hb ht)
    have hw : a ∈ U.window := by
      by_contra na
      rw [ha.2 na,hb.2 (fun h ↦ na (same.mpr h)),mix_self,mix_self] at e
      exact apart e
    have hw' := same.mp hw
    have z := (U.mix_height ha t).symm.trans ((congrArg (fun p : Space ↦ p.2.2) e).trans (U.mix_height hb t))
    have hor := congrArg U.displacement e
    rw [U.mix_displacement ha hw,U.mix_displacement hb hw',← z] at hor
    have zero := (mul_eq_mul_left_iff.mp hor).resolve_left (fun eq ↦ apart (coords eq z))
    exact ⟨hw,hw',z,(U.factor_zero_iff hw.2 ht).mp zero⟩
  · rintro ⟨hw,hw',z,mid,angle⟩
    have zero := (U.factor_zero_iff hw.2 ht).mpr ⟨mid,angle⟩
    apply coords
    · rw [U.mix_displacement ha hw,U.mix_displacement hb hw',← z,zero,zero_mul,zero_mul]
    · exact (U.mix_height ha t).trans (z.trans (U.mix_height hb t).symm)

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

/-- Interpolate an old core to its copy after the twist, using the angular
parameter of the move and leaving the exterior fixed. -/
noncomputable def turnHomotopy (i : Fin m) (t u : ℝ) : Space :=
  (1-t) • P.link.curve i u + t • Q.link.curve (h.components i.succ) u

/-- Complete coincidence locus of two distinct components of the linear
twist homotopy, including windows with several strands of either component. -/
theorem turnHomotopy_eq_iff {i j : Fin m} (ne : i ≠ j) {t : ℝ} (ht : t ∈ Icc 0 1) (u v : ℝ) :
    h.turnHomotopy i t u = h.turnHomotopy j t v ↔
      P.link.curve i u ∈ h.cylinder.window ∧ P.link.curve j v ∈ h.cylinder.window ∧
      (P.link.curve i u).2.2 = (P.link.curve j v).2.2 ∧ t = 1/2 ∧ h.cylinder.angle (P.link.curve i u).2.2 = π := by
  let U := h.cylinder
  let a := P.link.curve i u
  let b := P.link.curve j v
  let a' := Q.link.curve (h.components i.succ) u
  let b' := Q.link.curve (h.components j.succ) v
  have ha : U.replaces a a' := h.replaces_curve i u
  have hb : U.replaces b b' := h.replaces_curve j v
  have apart : a ≠ b := fun e ↦ disjoint_left.mp (P.link.pairwise_disjoint_range_curve ne) (mem_range_self u) ⟨v,e.symm⟩
  exact U.mix_eq_iff ha hb apart ht

end FennRourkeInsertion
end Turaev94.KirbyCalculus
