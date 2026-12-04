/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.TwistFibers
import Turaev94.KirbyCalculus.MovesProofs.CoincidenceSigns
import all Turaev94.KirbyCalculus.MovesProofs.LinkCoincidences
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeSeparated
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeProfile
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linking of the inserted meridian with a turned surgery component

Move the tilted meridian to a horizontal circle while straightening the
enclosed strands. Sweep this circle out from a point off the finitely many
vertical cores. Each passage through the middle disk contributes the sign
of its height derivative.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function Metric Topology Filter MeasureTheory
open CrossingPaths PlanarIntersection FramedLinkDiagram
open scoped ContDiff

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

private noncomputable def diskSweep (c : ℂ) (R z : ℝ) (p : ℝ × ℝ) : Space :=
  (c.re+p.1*(R*cos p.2),c.im+p.1*(R*sin p.2),z)

private theorem diskSweep_smooth (c : ℂ) (R z : ℝ) : ContDiff ℝ ∞ (diskSweep c R z) := by
  unfold diskSweep
  fun_prop

private theorem diskSweep_periodic (c : ℂ) (R z t : ℝ) : Periodic (fun u ↦ diskSweep c R z (t,u)) (2*π) :=
  fun u ↦ by simp [diskSweep,Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem diskSweep_xy (c : ℂ) (R z t u : ℝ) :
    let p := diskSweep c R z (t,u)
    (⟨p.1,p.2.1⟩ : ℂ) = c + t • circleMap 0 R u := by
  apply Complex.ext <;> simp [diskSweep,circleMap_zero_re,circleMap_zero_im]

private theorem exists_shifted_disk (i : Fin m) :
    ∃ c : ℂ, c ∉ range h.strands.position ∧
      (∀ a, dist (h.strands.position a) c < h.cylinder.radius) ∧
      dist c h.cylinder.center < h.cylinder.radius ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (Q.link.curve (h.components 0))
        (Q.link.curve (h.components i.succ)) 0 (2*π) =
        arcIntegral r (fun u ↦ diskSweep c h.cylinder.radius h.cylinder.midHeight (1,u))
          (P.link.curve i) 0 (2*π) := by
  let U := h.cylinder
  obtain ⟨r₀,hr₀,lt,core⟩ := h.exists_inner_radius
  have gap : 0 < U.radius-r₀ := sub_pos.mpr lt
  obtain ⟨c,hc,hball⟩ := ((finite_range h.strands.position).countable.dense_compl ℂ).exists_mem_open
    (isOpen_ball (x := U.center) (ε := U.radius-r₀)) (nonempty_ball.mpr gap)
  have shift : dist c U.center < U.radius-r₀ := hball
  have rad a : dist (h.strands.position a) U.center ≤ r₀ := by
    rw [dist_eq_norm]
    exact core _ ⟨Or.inl (h.strands.middlePoint_mem_range a),h.strands.middlePoint_mem_window a⟩
  refine ⟨c,hc,fun a ↦ ?_,by linarith,?_⟩
  · calc
      _ ≤ dist (h.strands.position a) U.center + dist c U.center := dist_triangle_right ..
      _ < _ := by linarith [rad a]
  let A := Q.link.curve (h.components 0)
  let B := Q.link.curve (h.components i.succ)
  let L := P.link.curve i
  let M (u : ℝ) := diskSweep c U.radius U.midHeight (1,u)
  let f (p : ℝ × ℝ) := (1-p.1) • A p.2 + p.1 • M p.2
  let g (p : ℝ × ℝ) := (1-p.1) • B p.2 + p.1 • L p.2
  have smM : ContDiff ℝ ∞ M := (diskSweep_smooth ..).comp (contDiff_const.prodMk contDiff_id)
  have sf : ContDiff ℝ ∞ f := ((contDiff_const.sub contDiff_fst).smul ((Q.link.contDiff_curve _).comp contDiff_snd)).add
    (contDiff_fst.smul (smM.comp contDiff_snd))
  have sg : ContDiff ℝ ∞ g := ((contDiff_const.sub contDiff_fst).smul ((Q.link.contDiff_curve _).comp contDiff_snd)).add
    (contDiff_fst.smul ((P.link.contDiff_curve _).comp contDiff_snd))
  have mov (t u : ℝ) : U.displacement (f (t,u)) = circleMap 0 U.radius u + t • (c-U.center) := by
    have a : A u = U.meridian u := h.meridian_curve u
    simp only [f,a,TwistCylinder.meridian,M,diskSweep,TwistCylinder.displacement,
      circleMap,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    apply Complex.ext <;> simp <;> ring
  have track t (ht : t ∈ Icc (0:ℝ) 1) u :
      f (t,u) ∈ U.window ∧ r₀ < ‖U.displacement (f (t,u))‖ := by
    have offset : ‖t • (c-U.center)‖ ≤ dist c U.center := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have R := norm_circleMap_zero U.radius u
    rw [abs_of_pos U.radius_pos] at R
    have le₁ := norm_add_le (circleMap 0 U.radius u) (t • (c-U.center))
    have le₂ := norm_sub_le (circleMap 0 U.radius u + t • (c-U.center)) (t • (c-U.center))
    rw [add_sub_cancel_right] at le₂
    have z : (f (t,u)).2.2 ∈ Icc U.bottom U.top := by
      change (1-t) • (A u).2.2 + t • U.midHeight ∈ _
      have az : (A u).2.2 ∈ Ioo U.bottom U.top := by
        rw [show A u = _ from h.meridian_curve u]
        exact U.meridian_height u
      exact convex_Icc _ _ (Ioo_subset_Icc_self az)
        (Ioo_subset_Icc_self U.midHeight_mem) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel ..)
    exact ⟨⟨by rw [mov]; linarith,z⟩,by rw [mov]; linarith⟩
  have hom := eventually_arcIntegral_eq_of_homotopy sf.continuous sg.continuous
    (fun _ ↦ sf.comp (contDiff_const.prodMk contDiff_id)) (fun _ ↦ sg.comp (contDiff_const.prodMk contDiff_id))
    (fun t u ↦ by simp only [f,A,M,Q.link.periodic_curve _ u,diskSweep_periodic c U.radius U.midHeight 1 u])
    (fun t u ↦ by simp only [g,B,L,Q.link.periodic_curve _ u,P.link.periodic_curve _ u]) (by
      intro t ht u v eq
      have rep := h.replaces_curve i v
      by_cases hw : L v ∈ U.window
      · have bd := core (L v) ⟨Or.inl (P.link.range_curve_subset_range_lifted i (mem_range_self v)),hw⟩
        have rot : B v = U.rotate (L v) := rep.1 hw
        have aff : U.displacement (g (t,v)) = (1-t) • U.displacement (B v) + t • U.displacement (L v) := by
          apply Complex.ext <;> simp [TwistCylinder.displacement,g] <;> ring
        have le := norm_add_le ((1-t) • U.displacement (B v)) (t • U.displacement (L v))
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2),
          rot,U.norm_displacement_rotate,← add_mul,sub_add_cancel,one_mul] at le
        have sep := (track t ht u).2
        rw [eq,aff,rot] at sep
        exact sep.not_ge (le.trans bd)
      · have same : g (t,v) = L v := by
          simp only [g,show B v = L v from rep.2 hw,← add_smul,sub_add_cancel,one_smul]
        exact hw ((eq.trans same) ▸ (track t ht u).1))
  simpa [f,g,A,B,L,M] using hom

private theorem exists_diskCoordinates {c w : ℂ} {R : ℝ} (hR : 0 < R) (hne : w ≠ c) (hlt : dist w c < R) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ico (0:ℝ) (2*π), c + t • circleMap 0 R u = w := by
  let z := w-c
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨u,hu,e⟩ := (periodic_circleMap 0 R).exists_mem_Ico₀ two_pi_pos z.arg
  refine ⟨‖z‖/R,⟨div_pos hz hR,(div_lt_one hR).mpr (by simpa [z,dist_eq_norm] using hlt)⟩,u,hu,?_⟩
  rw [← e,circleMap_zero,Complex.real_smul,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast hR.ne'),
    Complex.norm_mul_exp_arg_mul_I]
  exact add_sub_cancel ..

private theorem diskCoordinates_unique {R t s u v : ℝ} (hR : 0 < R) (ht : 0 < t) (hs : 0 ≤ s)
    (hu : u ∈ Ico 0 (2*π)) (hv : v ∈ Ico 0 (2*π))
    (e : t • circleMap 0 R u = s • circleMap 0 R v) : t = s ∧ u = v := by
  have n := congrArg norm e
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos ht,abs_of_nonneg hs,norm_circleMap_zero] at n
  have ts : t = s := mul_right_cancel₀ (abs_ne_zero.mpr hR.ne') n
  subst s
  exact ⟨rfl,injOn_circleMap_of_abs_sub_le' hR.ne' (by rw [sub_zero]) hu hv ((smul_right_injective _ ht.ne') e)⟩

private theorem det_diskSweep (c : ℂ) (R z : ℝ) (L : ℝ → Space) (hs : ContDiff ℝ ∞ L) (x : Fin 3 → ℝ) :
    (fderiv ℝ (homotopyDisplacement (diskSweep c R z) (fun p ↦ L p.2)) x).det =
      -(x 0)*R^2*deriv (fun v ↦ (L v).2.2) (x 2) := by
  rw [det_homotopyDisplacement (diskSweep c R z) (fun p ↦ L p.2) (diskSweep_smooth ..) (hs.comp contDiff_snd)]
  let t := x 0
  let u := x 1
  let v := x 2
  have t' : HasDerivAt (fun a ↦ diskSweep c R z (a,u)) (R*cos u,R*sin u,0) t := by
    unfold diskSweep
    simpa only [id_eq,one_mul] using
      ((((hasDerivAt_id t).mul_const (R*cos u)).const_add c.re).prodMk
        ((((hasDerivAt_id t).mul_const (R*sin u)).const_add c.im).prodMk (hasDerivAt_const t z)))
  have u' : HasDerivAt (fun a ↦ diskSweep c R z (t,a))
      (t*(R*(-sin u)),t*(R*cos u),0) u :=
    (((((hasDerivAt_cos u).const_mul R).const_mul t).const_add c.re).prodMk
      (((((hasDerivAt_sin u).const_mul R).const_mul t).const_add c.im).prodMk (hasDerivAt_const u z)))
  let zz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have v' := (zz.hasFDerivAt.comp_hasDerivAt v (hs.differentiable (by simp) v).hasDerivAt).deriv
  change deriv (fun a ↦ (L a).2.2) v = (deriv L v).2.2 at v'
  change orientedVolume (deriv (fun a ↦ diskSweep c R z (a,u)) t - deriv (fun _ : ℝ ↦ L v) t)
    (deriv (fun a ↦ diskSweep c R z (t,a)) u) (-deriv L v) = _
  rw [t'.deriv,u'.deriv,deriv_const,sub_zero,v']
  simp only [orientedVolume,Prod.fst_neg,Prod.snd_neg,neg_mul,sub_zero,zero_mul,add_zero]
  linear_combination -(t*R^2*(deriv L v).2.2) * Real.sin_sq_add_cos_sq u

private theorem eventually_diskSweep_eq (i : Fin m) (c : ℂ) (hc : c ∉ range h.strands.position)
    (rad : ∀ a, dist (h.strands.position a) c < h.cylinder.radius) (shift : dist c h.cylinder.center < h.cylinder.radius) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (fun u ↦ diskSweep c h.cylinder.radius h.cylinder.midHeight (1,u))
      (P.link.curve i) 0 (2*π) = -(h.strands.algebraicStrands i : ℝ) * ∫ y, density r y := by
  classical
  let U := h.cylinder
  let V := h.strands
  let f := diskSweep c U.radius U.midHeight
  let L := P.link.curve i
  have param (a : V.ComponentStrand i) := exists_diskCoordinates U.radius_pos
    (show V.position a.val ≠ c from fun e ↦ hc ⟨_,e⟩) (rad a.val)
  choose t ht u hu pos using param
  let v (a : V.ComponentStrand i) := (V.middleParameter a.val).2.val
  let p (a : V.ComponentStrand i) : Fin 3 → ℝ := ![t a,u a,v a]
  have atp a : f (t a,u a) = L (v a) := by
    rw [show L (v a) = _ from V.curve_middleParameter a]
    have xy := (diskSweep_xy c U.radius U.midHeight (t a) (u a)).trans (pos a)
    exact Prod.ext (congrArg Complex.re xy) (Prod.ext (congrArg Complex.im xy) rfl)
  have roots (x : Fin 3 → ℝ) (htx : x 0 ∈ Icc 0 1) (hux : ∀ j : Fin 2, x j.succ ∈ Ico 0 (2*π)) :
      f (x 0,x 1) = L (x 2) ↔ x ∈ range p := by
    constructor
    · intro eq
      have xy := diskSweep_xy c U.radius U.midHeight (x 0) (x 1)
      change (⟨(f _).1,(f _).2.1⟩ : ℂ) = _ at xy
      have win : L (x 2) ∈ U.window := by
        rw [← eq]
        refine ⟨?_,Ioo_subset_Icc_self U.midHeight_mem⟩
        change ‖(⟨(f _).1,(f _).2.1⟩ : ℂ) - U.center‖ ≤ _
        rw [xy,show c + x 0 • circleMap 0 U.radius (x 1) - U.center = c-U.center + x 0 • circleMap 0 U.radius (x 1) by abel]
        have bd := norm_add_le (c-U.center) (x 0 • circleMap 0 U.radius (x 1))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg htx.1,norm_circleMap_zero,abs_of_pos U.radius_pos] at bd
        rw [dist_eq_norm] at shift
        nlinarith [mul_le_of_le_one_left U.radius_pos.le htx.2]
      obtain ⟨a,ev⟩ := (V.exists_componentStrand_iff (i := i) (hux 1)).mpr ⟨win,congrArg (fun y : Space ↦ y.2.2) eq.symm⟩
      have e := (atp a).trans ((congrArg L ev).trans eq.symm)
      have xy' := (diskSweep_xy c U.radius U.midHeight (t a) (u a)).symm.trans
        ((congrArg (fun y : Space ↦ (⟨y.1,y.2.1⟩ : ℂ)) e).trans xy)
      have both := diskCoordinates_unique U.radius_pos (ht a).1 htx.1 (hu a) (hux 0) (add_left_cancel xy')
      exact ⟨a,funext fun j ↦ by fin_cases j; exact both.1; exact both.2; exact ev⟩
    · rintro ⟨a,rfl⟩
      exact atp a
  let dz (a : V.ComponentStrand i) := deriv (fun y ↦ (L y).2.2) (v a)
  have det a : (fderiv ℝ (homotopyDisplacement f (fun y ↦ L y.2)) (p a)).det = -(t a)*U.radius^2*dz a :=
    det_diskSweep c U.radius U.midHeight L (P.link.contDiff_curve _) (p a)
  have dzne a : dz a ≠ 0 := (V.tangent_middleParameter a).2
  have variation := eventually_arcIntegral_sub_eq_sum_fiber (diskSweep_smooth c U.radius U.midHeight)
    ((P.link.contDiff_curve i).comp contDiff_snd)
    (diskSweep_periodic c U.radius U.midHeight) (fun _ ↦ P.link.periodic_curve _) p
    (fun a b e ↦ V.middleParameter_injective (i := i) (congrFun e 2))
    (fun a ↦ ⟨ht a,fun j ↦ by fin_cases j; exact hu a; exact (V.middleParameter a.val).2.property⟩) roots
    (fun a ↦ (det a).symm ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ht a).1.ne') (pow_ne_zero _ U.radius_pos.ne')) (dzne a))
  filter_upwards [variation] with r eq
  have zero : arcIntegral r (fun u ↦ diskSweep c U.radius U.midHeight (0,u)) L 0 (2*π) = 0 := by
    simp [diskSweep,arcIntegral,integrand,kernel]
  change arcIntegral r (fun u ↦ f (1,u)) L 0 (2*π) - arcIntegral r (fun u ↦ f (0,u)) L 0 (2*π) = _ at eq
  rw [zero,sub_zero] at eq
  rw [eq]
  congr 1
  unfold VerticalStrands.algebraicStrands
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change (if 0 < (fderiv ℝ (homotopyDisplacement f (fun y ↦ L y.2)) (p a)).det then (1:ℝ) else -1) = _
  rw [det]
  have neg : -(t a)*U.radius^2 < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (ht a).1) (sq_pos_of_pos U.radius_pos)
  change (if 0 < _ * dz a then (1:ℝ) else -1) = -(if 0 < dz a then (1:ℝ) else -1)
  rcases lt_or_gt_of_ne (dzne a) with n | y
  · rw [ite_eq_left (mul_pos_of_neg_of_neg neg n),ite_eq_right n.not_gt,neg_neg]
  · rw [ite_eq_right (mul_neg_of_neg_of_pos neg y).not_gt,ite_eq_left y]

/-- Linking the inserted meridian with an old component counts all its
upward passages through the middle disk minus its downward passages. -/
theorem meridian_linkingMatrix_eq_algebraicStrands (i : Fin m) :
    Q.link.linkingMatrix (h.components 0) (h.components i.succ) = h.strands.algebraicStrands i := by
  obtain ⟨c,hc,rad,shift,move⟩ := h.exists_shifted_disk i
  have sweep := h.eventually_diskSweep_eq i c hc rad shift
  have count := eventually_arcIntegral_eq_linkingMatrix Q.link (h.components.injective.ne (Fin.succ_ne_zero i).symm)
  obtain ⟨r,e,d,s,hr⟩ := (count.and (move.and (sweep.and self_mem_nhdsWithin))).exists
  have eq := e.symm.trans (d.trans s)
  have nz := (integral_density_pos (show 0 < r from hr)).ne'
  exact_mod_cast neg_inj.mp (mul_right_cancel₀ nz eq)

end FennRourkeInsertion
end Turaev94.KirbyCalculus
