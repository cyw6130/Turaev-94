/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.MeridianStrands
import Turaev94.KirbyCalculus.MovesProofs.CoincidenceSigns
import all Turaev94.KirbyCalculus.MovesProofs.TwistHomotopy
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import Turaev94.KirbyCalculus.MovesProofs.FennRourkeProfile
import Turaev94.RibbonGraphs.RealizationProofs.CrossingGeometry
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import all Turaev94.KirbyCalculus.MovesProofs.LinkCoincidences
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Local multiplicities for the full twist

Use a smooth rotation profile with a unique regular half-turn at the
middle disk. The linear interpolation has one coincidence for each ordered
pair of passages of distinct components. Its sign is minus the product
of their oriented intersection signs with the disk.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function Metric Topology Filter
open scoped ContDiff

namespace TwistCylinder

private noncomputable def standardAngle (U : TwistCylinder) (z : ℝ) : ℝ :=
  2*π*crossingTime ((z-U.bottom)/(U.top-U.bottom))

private theorem standardAngle_smooth (U : TwistCylinder) : ContDiff ℝ ∞ U.standardAngle :=
  contDiff_const.mul (contDiff_crossingTime.comp (by fun_prop))

private theorem standardAngle_below (U : TwistCylinder) {z : ℝ} (h : z ≤ U.bottom) : U.standardAngle z = 0 := by
  rw [standardAngle,crossingTime_bottom,mul_zero]
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr U.height_pos.le)).trans (by norm_num)

private theorem standardAngle_above (U : TwistCylinder) {z : ℝ} (h : U.top ≤ z) : U.standardAngle z = 2*π := by
  rw [standardAngle,crossingTime_top,mul_one]
  exact (show (3:ℝ)/4 ≤ 1 by norm_num).trans ((one_le_div₀ (sub_pos.mpr U.height_pos)).mpr (by linarith))

private noncomputable def standardProfile (U : TwistCylinder) : TwistCylinder where
  center := U.center
  radius := U.radius
  radius_pos := U.radius_pos
  bottom := U.bottom
  top := U.top
  height_pos := U.height_pos
  angle := U.standardAngle
  smooth := U.standardAngle_smooth
  monotone := by
    intro x y h
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*π)
    apply Real.smoothTransition.monotone
    change 2*((x-U.bottom)/(U.top-U.bottom))-1/2 ≤ 2*((y-U.bottom)/(U.top-U.bottom))-1/2
    linarith [div_le_div_of_nonneg_right (sub_le_sub_right h U.bottom) (sub_nonneg.mpr U.height_pos.le)]
  below := fun _ ↦ U.standardAngle_below
  above := fun _ ↦ U.standardAngle_above

private theorem standardAngle_eq_pi_iff (U : TwistCylinder) (z : ℝ) : U.standardAngle z = π ↔ z = U.midHeight := by
  unfold standardAngle midHeight
  rw [show 2*π*crossingTime ((z-U.bottom)/(U.top-U.bottom)) = π ↔
    crossingTime ((z-U.bottom)/(U.top-U.bottom)) = 1/2 by constructor <;> intro h <;> nlinarith [pi_pos],
    crossingTime_eq_half_iff,div_eq_iff (sub_pos.mpr U.height_pos).ne']
  constructor <;> intro h <;> linarith

private theorem hasDerivAt_standardAngle (U : TwistCylinder) :
    HasDerivAt U.standardAngle (8*π/(U.top-U.bottom)) U.midHeight := by
  have hz : (U.midHeight-U.bottom)/(U.top-U.bottom) = 1/2 := by
    rw [div_eq_iff (sub_pos.mpr U.height_pos).ne']; unfold midHeight; ring
  have d := (((hasDerivAt_id U.midHeight).sub_const U.bottom).div_const (U.top-U.bottom))
  have hf : HasDerivAt crossingTime 4 ((U.midHeight-U.bottom)/(U.top-U.bottom)) := hz ▸ hasDerivAt_crossingTime_half
  convert (hf.comp U.midHeight d).const_mul (2*π) using 1 <;> first | rfl | ring

private noncomputable def strandMix (U : TwistCylinder) (d : ℂ) (t z : ℝ) : Space :=
  let θ := U.standardAngle z
  (U.center.re + (1-t)*d.re + t*(cos θ*d.re-sin θ*d.im),
   U.center.im + (1-t)*d.im + t*(sin θ*d.re+cos θ*d.im), z)

private theorem mix_rotate_eq (U : TwistCylinder) (t : ℝ) (p : Space) :
    mix t p (U.standardProfile.rotate p) = strandMix U (U.displacement p) t p.2.2 := by
  ext <;> simp [standardProfile,TwistCylinder.rotate,mix,strandMix,displacement,circleMap_zero_re,circleMap_zero_im,
    Complex.mul_re,Complex.mul_im] <;> ring

private theorem deriv_strandMix_time (U : TwistCylinder) (d : ℂ) (t : ℝ) :
    deriv (fun s ↦ strandMix U d s U.midHeight) t = (-2*d.re,-2*d.im,0) := by
  have hθ := (U.standardAngle_eq_pi_iff _).mpr rfl
  have eq : (fun s ↦ strandMix U d s U.midHeight) = (fun s : ℝ ↦
      ((U.center.re+d.re)+s*(-2*d.re),(U.center.im+d.im)+s*(-2*d.im),U.midHeight)) := by
    funext s
    ext <;> simp [strandMix,hθ] <;> ring
  rw [eq]
  apply HasDerivAt.deriv
  simpa only [id_eq,one_mul] using
    ((((hasDerivAt_id t).mul_const (-2*d.re)).const_add _).prodMk
      ((((hasDerivAt_id t).mul_const (-2*d.im)).const_add _).prodMk (hasDerivAt_const t U.midHeight)))

private theorem hasDerivAt_strandMix_height (U : TwistCylinder) (d : ℂ) :
    let k := (8*π/(U.top-U.bottom))/2
    HasDerivAt (strandMix U d (1/2)) (k*d.im,-k*d.re,1) U.midHeight := by
  let a := 8*π/(U.top-U.bottom)
  have co : HasDerivAt (fun z ↦ cos (U.standardAngle z)) 0 U.midHeight := by
    simpa only [(U.standardAngle_eq_pi_iff _).mpr rfl,sin_pi,neg_zero,zero_mul] using U.hasDerivAt_standardAngle.cos
  have si : HasDerivAt (fun z ↦ sin (U.standardAngle z)) (-a) U.midHeight := by
    simpa only [(U.standardAngle_eq_pi_iff _).mpr rfl,cos_pi,neg_one_mul] using U.hasDerivAt_standardAngle.sin
  have dx := ((((co.mul_const d.re).sub (si.mul_const d.im)).const_mul (1/2:ℝ)).const_add (U.center.re+(1-1/2)*d.re))
  have dy := ((((si.mul_const d.re).add (co.mul_const d.im)).const_mul (1/2:ℝ)).const_add (U.center.im+(1-1/2)*d.im))
  convert dx.prodMk (dy.prodMk (hasDerivAt_id U.midHeight)) using 1
  all_goals ext <;> dsimp [a,strandMix] <;> ring

end TwistCylinder

namespace VerticalStrands

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {U : TwistCylinder} (V : VerticalStrands P U)

private theorem strandMix_derivatives {i : Fin m} (a : V.ComponentStrand i) (after : ℝ → Space)
    (rep : ∀ u, U.standardProfile.replaces (P.link.curve i u) (after u)) :
    let v := (V.middleParameter a.val).2.val
    let z (u : ℝ) := (P.link.curve i u).2.2
    let d := V.position a.val - U.center
    let k := (8*π/(U.top-U.bottom))/2
    let f (t u : ℝ) := mix t (P.link.curve i u) (after u)
    deriv (fun t ↦ f t v) (1/2) = (-2*d.re,-2*d.im,0) ∧
      deriv (f (1/2)) v = (k*d.im*deriv z v,-k*d.re*deriv z v,deriv z v) := by
  dsimp only
  let v := (V.middleParameter a.val).2.val
  let z (u : ℝ) := (P.link.curve i u).2.2
  let d := V.position a.val - U.center
  have middle : z v = U.midHeight := congrArg (fun p : Space ↦ p.2.2) (V.curve_middleParameter a)
  have nearz := (P.link.contDiff_curve i).continuous.snd.snd.continuousAt
    (isOpen_Ioo.mem_nhds (middle ▸ U.midHeight_mem))
  have localEq : ∀ᶠ u in 𝓝 v, ∀ t, mix t (P.link.curve i u) (after u) = U.strandMix d t (z u) := by
    filter_upwards [(V.tangent_middleParameter a).1,nearz] with u xy hz t
    have win : P.link.curve i u ∈ U.standardProfile.window := by
      refine ⟨?_,Ioo_subset_Icc_self hz⟩
      change ‖(⟨_,_⟩ : ℂ)-U.center‖ ≤ 2*U.radius
      rw [xy,← dist_eq_norm]
      linarith [U.radius_pos,V.link_inside a.val]
    rw [(rep u).1 win,U.mix_rotate_eq]
    exact congrArg (fun e ↦ U.strandMix e t (z u)) (congrArg (fun w ↦ w-U.center) xy)
  constructor
  · have e := localEq.self_of_nhds
    rw [funext e,middle]
    exact U.deriv_strandMix_time d _
  · have e : (fun u ↦ mix (1/2) (P.link.curve i u) (after u)) =ᶠ[𝓝 v] (U.strandMix d (1/2)) ∘ z :=
      localEq.mono fun _ h ↦ h _
    rw [e.deriv_eq]
    have z' : HasDerivAt z (deriv z v) v := ((P.link.contDiff_curve i).snd.snd.differentiable (by simp) v).hasDerivAt
    have h' := U.hasDerivAt_strandMix_height d
    dsimp only at h'
    rw [← middle] at h'
    rw [(h'.hasFDerivAt.comp_hasDerivAt v z').deriv]
    ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply,mul_comm,d,z,v]

end VerticalStrands

namespace FennRourkeInsertion

open FramedLinkDiagram PlanarIntersection CrossingPaths MeasureTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)}

private theorem exists_standard_twist (h : FennRourkeInsertion P Q) :
    ∃ J : SpaceIsotopy, ∀ i u, h.cylinder.standardProfile.replaces (P.link.curve i u)
      (J.forward (1,Q.link.curve (h.components i.succ) u)) := by
  let U := h.cylinder
  obtain ⟨J,fix,_,inside⟩ := h.exists_isotopy_changing_profile U.standardAngle U.standardAngle_smooth (by
    intro z hz
    rcases not_and_or.mp hz with low | high
    · rw [U.standardAngle_below (le_of_not_gt low),U.below _ (le_of_not_gt low)]
    · rw [U.standardAngle_above (le_of_not_gt high),U.above _ (le_of_not_gt high)])
  refine ⟨J,fun i u ↦ ⟨fun hw ↦ ?_,fun hw ↦ ?_⟩⟩
  · rw [(h.replaces_curve i u).1 hw]
    exact inside _ ⟨Or.inl (P.link.range_curve_subset_range_lifted i (mem_range_self u)),hw⟩
  · rw [(h.replaces_curve i u).2 hw]
    exact fix _ _ hw

private theorem twist_pair_volume (a b : ℂ) (k v w : ℝ) :
    orientedVolume ((-2*a.re,-2*a.im,0) - (-2*b.re,-2*b.im,0))
      (k*a.im*v,-k*a.re*v,v) (-(k*b.im*w,-k*b.re*w,w)) = -2*k*‖a-b‖^2*v*w := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [orientedVolume]
  ring

private theorem eventually_twist_difference (h : FennRourkeInsertion P Q) {i j : Fin m} (ne : i ≠ j)
    (J : SpaceIsotopy) (rep : ∀ i u, h.cylinder.standardProfile.replaces (P.link.curve i u)
      (J.forward (1,Q.link.curve (h.components i.succ) u))) :
    let A i u := J.forward (1,Q.link.curve (h.components (Fin.succ i)) u)
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (A i) (A j) 0 (2*π) -
      arcIntegral r (P.link.curve i) (P.link.curve j) 0 (2*π) =
      -((h.strands.algebraicStrands i : ℝ) * h.strands.algebraicStrands j) * ∫ y, density r y := by
  classical
  let U := h.cylinder
  let V := h.strands
  let A (k : Fin m) (u : ℝ) := J.forward (1,Q.link.curve (h.components k.succ) u)
  let f (k : Fin m) (y : ℝ × ℝ) := mix y.1 (P.link.curve k y.2) (A k y.2)
  let v {k} (a : V.ComponentStrand k) := (V.middleParameter a.val).2.val
  let p (a : V.ComponentStrand i × V.ComponentStrand j) : Fin 3 → ℝ := ![1/2,v a.1,v a.2]
  have smoothA (k) : ContDiff ℝ ∞ (A k) := J.smooth.comp (contDiff_const.prodMk (Q.link.contDiff_curve _))
  have smoothf k : ContDiff ℝ ∞ (f k) := ((contDiff_const.sub contDiff_fst).smul ((P.link.contDiff_curve k).comp contDiff_snd)).add
    (contDiff_fst.smul ((smoothA k).comp contDiff_snd))
  have per k t : Periodic (fun u ↦ f k (t,u)) (2*π) := fun u ↦ by
    simp only [f,mix,A,P.link.periodic_curve _ u,Q.link.periodic_curve _ u]
  have rr x (ht : x 0 ∈ Icc (0:ℝ) 1) (hu : ∀ k : Fin 2, x k.succ ∈ Ico 0 (2*π)) :
      f i (x 0,x 1) = f j (x 0,x 2) ↔ x ∈ range p := by
    have apart := fun e ↦ disjoint_left.mp (P.link.pairwise_disjoint_range_curve ne) (mem_range_self (x 1)) ⟨x 2,Eq.symm e⟩
    rw [show f i (x 0,x 1) = f j (x 0,x 2) ↔ _ from U.standardProfile.mix_eq_iff (rep _ _) (rep _ _) apart ht]
    change (_ ∧ _ ∧ _ ∧ _ ∧ U.standardAngle _ = π) ↔ _
    rw [U.standardAngle_eq_pi_iff]
    constructor
    · rintro ⟨hi,hj,eq,half,mid⟩
      obtain ⟨a,ea⟩ := (V.exists_componentStrand_iff (hu 0)).mpr ⟨hi,mid⟩
      obtain ⟨b,eb⟩ := (V.exists_componentStrand_iff (hu 1)).mpr ⟨hj,eq ▸ mid⟩
      exact ⟨(a,b),funext fun k ↦ by fin_cases k; exact half.symm; exact ea; exact eb⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      have ea := (V.exists_componentStrand_iff (i := i) (V.middleParameter a.val).2.property).mp ⟨a,rfl⟩
      have eb := (V.exists_componentStrand_iff (i := j) (V.middleParameter b.val).2.property).mp ⟨b,rfl⟩
      exact ⟨ea.1,eb.1,ea.2.trans eb.2.symm,rfl,ea.2⟩
  let dz {k} (a : V.ComponentStrand k) := deriv (fun y ↦ (P.link.curve k y).2.2) (v a)
  let d {k} (a : V.ComponentStrand k) := V.position a.val-U.center
  let k := (8*π/(U.top-U.bottom))/2
  have hk : 0 < k := by dsimp [k]; positivity [sub_pos.mpr U.height_pos]
  have nd {l} (a : V.ComponentStrand l) : dz a ≠ 0 := (V.tangent_middleParameter a).2
  have mag (a : V.ComponentStrand i) (b : V.ComponentStrand j) : 0 < ‖d a-d b‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro eq
    have e := V.position_injective (sub_left_injective (sub_eq_zero.mp eq))
    exact ne (a.property.symm.trans ((congrArg (fun l ↦ (V.middleParameter l).1) e).trans b.property))
  have det (a : V.ComponentStrand i × V.ComponentStrand j) :
      (fderiv ℝ (homotopyDisplacement (f i) (f j)) (p a)).det =
        -2*k*‖d a.1-d a.2‖^2*dz a.1*dz a.2 := by
    rw [det_homotopyDisplacement (f i) (f j) (smoothf i) (smoothf j)]
    obtain ⟨a₀,a₁⟩ := V.strandMix_derivatives a.1 (A i) (rep i)
    obtain ⟨b₀,b₁⟩ := V.strandMix_derivatives a.2 (A j) (rep j)
    dsimp only at a₀ a₁ b₀ b₁
    change orientedVolume
      (deriv (fun t ↦ mix t (P.link.curve i (v a.1)) (A i (v a.1))) (1/2) -
        deriv (fun t ↦ mix t (P.link.curve j (v a.2)) (A j (v a.2))) (1/2))
      (deriv (fun u ↦ mix (1/2) (P.link.curve i u) (A i u)) (v a.1))
      (-deriv (fun u ↦ mix (1/2) (P.link.curve j u) (A j u)) (v a.2)) = _
    dsimp only [v]
    rw [a₀,b₀,a₁,b₁]
    exact twist_pair_volume ..
  have shift := eventually_arcIntegral_sub_eq_sum_fiber (smoothf i) (smoothf j) (per i) (per j) p
    (fun a b e ↦ Prod.ext (V.middleParameter_injective (i := i) (congrFun e 1))
      (V.middleParameter_injective (i := j) (congrFun e 2)))
    (fun a ↦ ⟨show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num,fun s ↦ by
      fin_cases s
      · exact (V.middleParameter a.1.val).2.property
      · exact (V.middleParameter a.2.val).2.property⟩) rr (fun a ↦ by
      rw [det]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne') (mag _ _).ne') (nd _)) (nd _))
  filter_upwards [shift] with r eq
  simp only [f,mix,sub_zero,one_smul,zero_smul,add_zero,sub_self,zero_add] at eq
  rw [eq]
  congr 1
  unfold VerticalStrands.algebraicStrands
  push_cast
  rw [Finset.sum_mul,← Finset.sum_neg_distrib,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  change (if 0 < (fderiv ℝ (homotopyDisplacement (f i) (f j)) (p (a,b))).det then (1:ℝ) else -1) = _
  rw [det (a,b)]
  change (if 0 < -2*k*‖d a-d b‖^2*dz a*dz b then (1:ℝ) else -1) =
    -((if 0 < dz a then 1 else -1)*(if 0 < dz b then 1 else -1))
  have neg : -2*k*‖d a-d b‖^2 < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hk) (mag a b)
  rcases lt_or_gt_of_ne (nd a) with na | pa <;> rcases lt_or_gt_of_ne (nd b) with nb | pb
  · simp only [ite_eq_right na.not_gt,ite_eq_right nb.not_gt,ite_eq_right (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg na) nb).not_gt]
    norm_num
  · simp only [ite_eq_right na.not_gt,ite_eq_left pb,ite_eq_left (mul_pos (mul_pos_of_neg_of_neg neg na) pb)]
    norm_num
  · simp only [ite_eq_left pa,ite_eq_right nb.not_gt,ite_eq_left (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos neg pa) nb)]
    norm_num
  · simp only [ite_eq_left pa,ite_eq_left pb,ite_eq_right (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg pa) pb).not_gt]
    norm_num

/-- Turning two distinct components adds the product of their meridian
linking numbers to their old mixed entry, for any strand bundle. -/
theorem linkingMatrix_succ_succ_of_ne (h : FennRourkeInsertion P Q) {i j : Fin m} (ne : i ≠ j) :
    Q.link.linkingMatrix (h.components i.succ) (h.components j.succ) = P.link.linkingMatrix i j +
      Q.link.linkingMatrix (h.components 0) (h.components i.succ) *
        Q.link.linkingMatrix (h.components 0) (h.components j.succ) := by
  obtain ⟨J,rep⟩ := h.exists_standard_twist
  have twist := h.eventually_twist_difference ne J rep
  let A (k : Fin m) (y : ℝ × ℝ) := J.forward (y.1,Q.link.curve (h.components k.succ) y.2)
  have sm k : ContDiff ℝ ∞ (A k) := J.smooth.comp (contDiff_fst.prodMk ((Q.link.contDiff_curve _).comp contDiff_snd))
  have ne' := h.components.injective.ne ((Fin.succ_injective _).ne ne)
  have move := eventually_arcIntegral_eq_of_homotopy (sm i).continuous (sm j).continuous
    (fun _ ↦ (sm i).comp (contDiff_const.prodMk contDiff_id)) (fun _ ↦ (sm j).comp (contDiff_const.prodMk contDiff_id))
    (fun _ u ↦ by simp only [A,Q.link.periodic_curve _ u]) (fun _ u ↦ by simp only [A,Q.link.periodic_curve _ u]) (by
      intro t ht u v e
      have eq := congrArg (fun p ↦ J.backward (t,p)) e
      simp only [A,J.left_inv t ht] at eq
      exact disjoint_left.mp (Q.link.pairwise_disjoint_range_curve ne') (mem_range_self _) ⟨_,eq.symm⟩)
  have counts := (eventually_arcIntegral_eq_linkingMatrix P.link ne).and (eventually_arcIntegral_eq_linkingMatrix Q.link ne')
  obtain ⟨r,eq,iso,⟨orig,target⟩,hr⟩ := (twist.and (move.and (counts.and self_mem_nhdsWithin))).exists
  simp only [A,J.start] at iso
  rw [← iso,target,orig] at eq
  rw [h.meridian_linkingMatrix_eq_algebraicStrands,h.meridian_linkingMatrix_eq_algebraicStrands]
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply mul_right_cancel₀ (integral_density_pos (show 0 < r from hr)).ne'
  linear_combination -eq

/-- The full Fenn–Rourke insertion splits off one positive square from the
symmetric surgery form, for any number and orientation of enclosed strands. -/
theorem signature_eq_add_one (h : FennRourkeInsertion P Q) : Q.link.signature = P.link.signature + 1 :=
  h.signature_eq_add_one_of_mixed (fun _ _ ne ↦ h.linkingMatrix_succ_succ_of_ne ne)

end FennRourkeInsertion
end Turaev94.KirbyCalculus
