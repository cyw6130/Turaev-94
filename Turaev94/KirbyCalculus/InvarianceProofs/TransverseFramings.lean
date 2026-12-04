/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.NormalWinding
public import Turaev94.KirbyCalculus.InvarianceProofs.FramedAnnuli

/-!
# Transverse directions along a parametrized link component

Resolve a spatial vector into its tangential part, its blackboard normal, and
the viewing direction. The last two coordinates give a nonzero complex number
precisely for a transverse vector. Its winding supplies a homotopy to the
explicit integer-twisted ribbon direction used for surgery.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.LinkProjection

open RibbonGraphs Real Function Set
open scoped ContDiff

private def planePart (p : Space) : ℂ := ⟨p.1,p.2.2⟩

private def frameVector (v : ℂ) (d α : ℝ) (z : ℂ) : Space :=
  (v.re*α-v.im*z.re,-d*α-z.im,v.im*α+v.re*z.re)

private theorem transverse_frameVector {v : ℂ} (hv : v ≠ 0) (d α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∀ a : ℝ, frameVector v d α z ≠ a • (v.re,-d,v.im) := by
  intro a he
  have hx : v.re*α-v.im*z.re = a*v.re := congrArg Prod.fst he
  have hy : v.im*α+v.re*z.re = a*v.im := congrArg (fun p : Space ↦ p.2.2) he
  have hd : -d*α-z.im = a*(-d) := congrArg (fun p : Space ↦ p.2.1) he
  have n : v.re^2+v.im^2 ≠ 0 := by
    simpa only [sq,← Complex.normSq_apply] using (Complex.normSq_pos.mpr hv).ne'
  have re : z.re = 0 := (mul_eq_zero.mp (show (v.re^2+v.im^2)*z.re = 0 by
    linear_combination v.re*hy - v.im*hx)).resolve_left n
  have tan : α-a = 0 := (mul_eq_zero.mp (show (v.re^2+v.im^2)*(α-a) = 0 by
    linear_combination v.re*hx+v.im*hy)).resolve_left n
  apply hz
  apply Complex.ext re
  change z.im = 0
  rw [sub_eq_zero.mp tan] at hd
  linarith

private theorem frameVector_coordinates {v : ℂ} (ne : v ≠ 0) (d : ℝ) (w : Space) :
    let c := planePart w/v
    frameVector v d c.re ⟨c.im,-w.2.1-d*c.re⟩ = w := by
  let c := planePart w/v
  have val : v*c = planePart w := mul_div_cancel₀ _ ne
  have hx := congrArg Complex.re val
  have hz := congrArg Complex.im val
  change frameVector v d c.re ⟨c.im,-w.2.1-d*c.re⟩ = w
  apply Prod.ext
  · simpa only [frameVector,Complex.mul_re,planePart] using hx
  · exact Prod.ext (by dsimp [frameVector]; ring) (by simpa only [frameVector,Complex.mul_im,planePart,add_comm] using hz)

/-- Every smooth periodic transverse field is homotopic through such fields
to an explicit integer rotation of the blackboard normal. -/
theorem exists_homotopy_ribbonDirection {m : ℕ} (L : LinkProjection m) (i : Fin m)
    (W : ℝ → Space) (hW : ContDiff ℝ ∞ W) (periodW : Periodic W (2*π))
    (indep : ∀ t (a : ℝ), W t ≠ a • deriv (L.curve i) t) :
    ∃ (k : ℤ) (H : ℝ × ℝ → Space), ContDiff ℝ ∞ H ∧
      (∀ u, Periodic (fun t ↦ H (u,t)) (2*π)) ∧
      (∀ t, H (0,t) = W t) ∧ (∀ t, H (1,t) = L.ribbonDirection i k t) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t (a : ℝ), H (u,t) ≠ a • deriv (L.curve i) t := by
  let v := deriv (L.plane i)
  let d := deriv (L.depth i)
  have hv : ContDiff ℝ ∞ v := (contDiff_infty_iff_deriv.mp (L.smooth_plane i)).2
  have hd : ContDiff ℝ ∞ d := (contDiff_infty_iff_deriv.mp (L.smooth_depth i)).2
  have pv : Periodic v (2*π) := fun t ↦ by
    rw [show v = deriv (L.plane i) from rfl,← deriv_comp_add_const,funext (L.periodic_plane i)]
  have pd : Periodic d (2*π) := fun t ↦ by
    rw [show d = deriv (L.depth i) from rfl,← deriv_comp_add_const,funext (L.periodic_depth i)]
  have tangent (t : ℝ) : deriv (L.curve i) t = ((v t).re,-d t,(v t).im) := by
    have h := ((L.smooth_plane i).differentiable (by decide) t).hasDerivAt
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).prodMk
      (((L.smooth_depth i).differentiable (by decide) t).hasDerivAt.neg.prodMk
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h))).deriv
  let c (t : ℝ) := planePart (W t)/v t
  have hplane : ContDiff ℝ ∞ (fun t ↦ planePart (W t)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hW.fst.prodMk hW.snd.snd)
  have hc : ContDiff ℝ ∞ c := by simpa only [c,div_eq_mul_inv,Pi.inv_apply] using hplane.mul (hv.inv (L.regular i))
  let z (t : ℝ) : ℂ := ⟨(c t).im,-(W t).2.1-d t*(c t).re⟩
  have hz : ContDiff ℝ ∞ z := Complex.equivRealProdCLM.symm.contDiff.comp
    ((Complex.imCLM.contDiff.comp hc).prodMk (hW.snd.fst.neg.sub (hd.mul (Complex.reCLM.contDiff.comp hc))))
  have pc : Periodic c (2*π) := fun t ↦ by simp only [c,pv t,periodW t]
  have pz : Periodic z (2*π) := fun t ↦ by simp only [z,pc t,pd t,periodW t]
  have coord (t) : frameVector (v t) (d t) (c t).re (z t) = W t :=
    frameVector_coordinates (L.regular i t) _ _
  have ne (t : ℝ) : z t ≠ 0 := by
    intro he
    apply indep t (c t).re
    rw [tangent,← coord t,he]
    ext <;> simp [frameVector,mul_comm]
  obtain ⟨k,N,smooth,per,start,last,nonzero⟩ := exists_homotopy_normal_winding z hz ne pz
  let H (p : ℝ × ℝ) := frameVector (v p.2) (d p.2) ((1-p.1)*(c p.2).re) (N p)
  refine ⟨k,H,?_,fun u t ↦ ?_,fun t ↦ ?_,fun t ↦ ?_,fun u hu t a ↦ ?_⟩
  · unfold H frameVector
    have cv := hv.comp (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd ℝ ℝ))
    have cc := hc.comp (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd ℝ ℝ))
    have x := Complex.reCLM.contDiff.comp cv
    have y := Complex.imCLM.contDiff.comp cv
    have a := ((contDiff_const (c := (1 : ℝ))).sub (contDiff_fst : ContDiff ℝ ∞ (@Prod.fst ℝ ℝ))).mul (Complex.reCLM.contDiff.comp cc)
    have b := Complex.reCLM.contDiff.comp smooth
    exact ((x.mul a).sub (y.mul b)).prodMk ((((hd.comp contDiff_snd).neg.mul a).sub
      (Complex.imCLM.contDiff.comp smooth)).prodMk ((y.mul a).add (x.mul b)))
  · simp only [H,pv t,pd t,pc t,per u t]
  · simpa [H,start] using coord t
  · simp [H,last,frameVector,ribbonDirection,v]
  · rw [tangent]
    exact transverse_frameVector (L.regular i t) _ _ (nonzero u hu t) a

end Turaev94.KirbyCalculus.LinkProjection
