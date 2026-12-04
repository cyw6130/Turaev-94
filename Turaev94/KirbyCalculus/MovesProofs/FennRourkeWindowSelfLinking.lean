/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowLinking
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowTransport
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeProfile
import all Turaev94.KirbyCalculus.MovesProofs.TwistMultiplicity
import all Turaev94.KirbyCalculus.MovesProofs.TwistHomotopy
import Turaev94.KirbyCalculus.MovesProofs.CoincidenceSigns
import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusPushApart
import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink

/-!
# Absolute framing of the turned annuli

A close parallel meets the middle disk on precisely the same passes as the
core. Distinct radial levels remain disjoint there, including on a repeated
pass of the same component. The regular coincidences in the linear twist
homotopy are indexed by all ordered pairs of passes.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function Filter Topology
open scoped ContDiff

noncomputable section

private abbrev Level := Icc (0:ℝ) 1
private def midLevel : Level := ⟨1/2,by norm_num⟩

namespace TwistCylinder

private theorem exists_standard_to_actual (U : TwistCylinder) :
    ∃ J : SpaceIsotopy, ∀ p ∈ U.turnDomain,
      J.forward (1,U.standardProfile.extendTurn false p) = U.extendTurn false p := by
  let a (p : Space) := U.radialWeight p * (U.angle p.2.2-U.standardAngle p.2.2)
  have ha : ContDiff ℝ ∞ a := U.smooth_radialWeight.mul
    ((U.smooth.comp contDiff_snd.snd).sub (U.standardAngle_smooth.comp contDiff_snd.snd))
  have ar t (p : Space) : a (U.rotateBy t p) = a p := by
    simp only [a,radialWeight,norm_displacement_rotateBy]
    rfl
  let J : SpaceIsotopy := {
    forward v := U.rotateBy (v.1*a v.2) v.2
    backward v := U.rotateBy (-(v.1*a v.2)) v.2
    smooth := U.smooth_rotateBy.comp ((contDiff_fst.mul (ha.comp contDiff_snd)).prodMk contDiff_snd)
    smooth_inv := U.smooth_rotateBy.comp ((contDiff_fst.mul (ha.comp contDiff_snd)).neg.prodMk contDiff_snd)
    left_inv t _ p := by rw [ar,rotateBy_add,neg_add_cancel,rotateBy_zero]
    right_inv t _ p := by rw [ar,rotateBy_add,add_neg_cancel,rotateBy_zero]
    start p := by rw [zero_mul,rotateBy_zero] }
  refine ⟨J,fun p hp ↦ ?_⟩
  by_cases hw : p ∈ U.window
  · have hr : ‖U.displacement p‖ < U.radius := hp.resolve_right (fun n ↦ n hw)
    have one : U.radialWeight p = 1 := smoothTransition.one_of_one_le ((le_div_iff₀
      (by positivity [U.radius_pos] : 0 < 3*U.radius^2)).mpr (by
        nlinarith [sq_lt_sq' (by linarith [U.radius_pos,norm_nonneg (U.displacement p)]) hr]))
    rw [U.extendTurn_inner false hr,U.standardProfile.extendTurn_inner false hr]
    change U.rotateBy (1*a (U.rotateBy _ p)) (U.rotateBy (U.standardAngle _) p) = U.rotateBy (U.angle _) p
    rw [one_mul,ar,rotateBy_add]
    simp [a,one]
  · rw [U.extendTurn_exterior false hw,U.standardProfile.extendTurn_exterior false hw]
    change U.rotateBy (1*a p) p = p
    have z : a p = 0 := by
      by_cases hr : ‖U.displacement p‖ ≤ 2*U.radius
      · have out : p.2.2 ∉ Icc U.bottom U.top := fun hz ↦ hw ⟨hr,hz⟩
        rcases not_and_or.mp out with lo | hi
        · simp [a,U.below _ (le_of_not_ge lo),U.standardAngle_below (le_of_not_ge lo)]
        · simp [a,U.above _ (le_of_not_ge hi),U.standardAngle_above (le_of_not_ge hi)]
      · have zero : U.radialWeight p = 0 := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith [U.radius_pos]) (le_of_not_ge hr) 2)) (by positivity))
        simp [a,zero]
    rw [z,mul_zero,rotateBy_zero]

private def middleDisk (U : TwistCylinder) := U.window ∩ {p : Space | p.2.2 = U.midHeight}

private def openCore (U : TwistCylinder) := {p : Space | ‖U.displacement p‖ < U.radius ∧ p.2.2 ∈ Ioo U.bottom U.top}

private theorem isOpen_openCore (U : TwistCylinder) : IsOpen U.openCore :=
  (isOpen_lt U.smooth_displacement.continuous.norm continuous_const).inter (isOpen_Ioo.preimage continuous_snd.snd)

end TwistCylinder

namespace VerticalStrands

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {U : TwistCylinder} (V : VerticalStrands P U)

private def normal (z : ℂ) : Space := (-z.im/‖z‖,0,z.re/‖z‖)

include V in
private theorem eventually_normal_horizontal (i : Fin m) (t : ℝ) (ht : P.link.curve i t ∈ U.openCore) :
    ∃ s : ℝ, ∀ᶠ u in 𝓝 t, normal (deriv (P.link.plane i) u) = (s,0,0) := by
  let v := deriv (P.link.plane i)
  have hw : P.link.curve i t ∈ U.window := ⟨ht.1.le.trans (by linarith [U.radius_pos]),Ioo_subset_Icc_self ht.2⟩
  obtain ⟨a,ha⟩ := (V.link_section _ hw).mp (P.link.range_curve_subset_range_lifted i (mem_range_self t))
  obtain ⟨flat,_⟩ := V.eventually_eq_position_and_deriv_height_ne i t a ha ht.2
  have x : (fun u ↦ (P.link.plane i u).re) =ᶠ[𝓝 t] fun _ ↦ (V.position a).re := flat.mono fun _ eq ↦ by
    have h := congrArg Complex.re eq
    exact h
  have zero : ∀ᶠ u in 𝓝 t, (v u).re = 0 := by
    filter_upwards [x.eventuallyEq_nhds] with u hu
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((P.link.smooth_plane i).differentiable (by simp) u).hasDerivAt).deriv.symm.trans
        (hu.deriv_eq.trans (deriv_const ..))
  have ne : (v t).im ≠ 0 := fun eq ↦ P.link.regular i t (Complex.ext zero.self_of_nhds eq)
  have cont := Complex.continuous_im.comp ((P.link.smooth_plane i).continuous_deriv (by simp))
  have norm_eq (z : ℂ) (h : z.re = 0) : ‖z‖ = |z.im| := by
    have sq := Complex.sq_norm z
    rw [Complex.normSq_apply,h] at sq
    nlinarith [sq_abs z.im,norm_nonneg z,abs_nonneg z.im]
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨1,?_⟩
    filter_upwards [zero,cont.continuousAt.eventually_lt_const lt] with u re im
    change normal (v u) = _
    change (v u).im < 0 at im
    simp only [normal,norm_eq (v u) re,abs_of_neg im,re,zero_div,div_self (neg_ne_zero.mpr im.ne)]
  · refine ⟨-1,?_⟩
    filter_upwards [zero,cont.continuousAt.eventually_const_lt gt] with u re im
    change normal (v u) = _
    change 0 < (v u).im at im
    simp only [normal,norm_eq (v u) re,abs_of_pos im,re,zero_div,neg_div,div_self im.ne']

private theorem exists_parallel_level (i : Fin m) (A : Annulus)
    (core : ∀ t, A.radianCircle midLevel t = P.link.curve i t)
    {ε : ℝ} (chart : ∀ t, P.link.curve i t ∈ U.window → ∀ y : ℝ,
      A.param (t/(2*π),y) = P.link.curve i t + (ε*(y-1/2)) • normal (deriv (P.link.plane i) t)) :
    ∃ r : Level, r < midLevel ∧
      (∀ t ∈ Ico 0 (2*π), A.radianCircle r t ∈ U.middleDisk ↔ P.link.curve i t ∈ U.middleDisk) ∧
      ∀ a : V.ComponentStrand i, ∃ d : ℂ, ∀ᶠ t in 𝓝 (V.middleParameter a.val).2.val,
        A.radianCircle r t = (d.re,d.im,(P.link.curve i t).2.2) := by
  let L := P.link.curve i
  let f (q : ℝ × ℝ) := A.param (q.1/(2*π),q.2)
  have cont : Continuous f := A.smooth.continuous.comp ((continuous_fst.div_const _).prodMk continuous_snd)
  have H := (P.link.contDiff_curve i).continuous
  have closed : IsClosed U.middleDisk := U.isClosed_window.inter (isClosed_eq continuous_snd.snd continuous_const)
  have atDisk {t} (ht : L t ∈ U.middleDisk) : L t ∈ U.openCore := by
    obtain ⟨a,ea⟩ := (V.link_section _ ht.1).mp (P.link.range_curve_subset_range_lifted i (mem_range_self t))
    exact ⟨(show ‖U.displacement (L t)‖ < _ by
      rw [TwistCylinder.displacement,ea,← dist_eq_norm]; exact V.link_inside a),
      (show (L t).2.2 = U.midHeight from ht.2) ▸ U.midHeight_mem⟩
  let W := (f ⁻¹' U.middleDiskᶜ ∪ (L ∘ Prod.fst) ⁻¹' U.openCore) ∩
    ((L ∘ Prod.fst) ⁻¹' U.middleDiskᶜ ∪ f ⁻¹' U.openCore)
  have openW : IsOpen W := ((closed.isOpen_compl.preimage cont).union
    (U.isOpen_openCore.preimage (H.comp continuous_fst))).inter
    ((closed.isOpen_compl.preimage (H.comp continuous_fst)).union (U.isOpen_openCore.preimage cont))
  obtain ⟨_,Y,_,oy,k,inY,good⟩ := generalized_tube_lemma (s := Icc 0 (2*π)) isCompact_Icc
    (isCompact_singleton (x := (1/2:ℝ))) openW (by
      rintro ⟨t,y⟩ ⟨_,hy⟩
      have ey : y = 1/2 := hy
      subst y
      change (f (t,1/2) ∉ U.middleDisk ∨ L t ∈ U.openCore) ∧ (L t ∉ U.middleDisk ∨ f (t,1/2) ∈ U.openCore)
      have eq : f (t,1/2) = L t := core t
      by_cases ht : L t ∈ U.middleDisk
      · exact ⟨.inr (atDisk ht),.inr (eq ▸ atDisk ht)⟩
      · exact ⟨.inl (eq ▸ ht),.inl ht⟩)
  have nb := oy.mem_nhds (inY (mem_singleton (1/2:ℝ)))
  have low : ∀ᶠ y in 𝓝[<] (1/2 : ℝ), y ∈ Ioo 0 (1/2:ℝ) := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨y,hy,hyY⟩ := (low.and
    (mem_nhdsWithin_of_mem_nhds nb)).exists
  let r : Level := ⟨y,⟨hy.1.le,hy.2.le.trans (by norm_num)⟩⟩
  have win {x : Space} (h : x ∈ U.openCore) : x ∈ U.window :=
    ⟨h.1.le.trans (by linarith [U.radius_pos]),Ioo_subset_Icc_self h.2⟩
  have height {t} (ht : L t ∈ U.openCore) : (A.radianCircle r t).2.2 = (L t).2.2 := by
    obtain ⟨s,hs⟩ := V.eventually_normal_horizontal i t ht
    change (A.param (_,y)).2.2 = _
    rw [chart t (win ht),hs.self_of_nhds]
    simp [L]
  refine ⟨r,hy.2,fun t ht ↦ ?_,fun a ↦ ?_⟩
  · have both := good (show (t,y) ∈ _ ×ˢ Y from ⟨k (Ico_subset_Icc_self ht),hyY⟩)
    constructor
    · intro hit
      have old := both.1.resolve_left fun no ↦ no hit
      exact ⟨win old,(height old).symm.trans hit.2⟩
    · intro hit
      have new := both.2.resolve_left fun no ↦ no hit
      exact ⟨win new,(height (atDisk hit)).trans hit.2⟩
  · let v := (V.middleParameter a.val).2.val
    have inside := atDisk ((V.exists_componentStrand_iff (i := i) (V.middleParameter a.val).2.property).mp ⟨a,rfl⟩)
    obtain ⟨s,hs⟩ := V.eventually_normal_horizontal i v inside
    let d : ℂ := ⟨(V.position a.val).re+(ε*(y-1/2))*s,(V.position a.val).im⟩
    refine ⟨d,?_⟩
    filter_upwards [hs,(V.tangent_middleParameter a).1,H.continuousAt (U.isOpen_openCore.mem_nhds inside)] with t hn hp ht
    have hx := congrArg Complex.re hp
    have hy := congrArg Complex.im hp
    change A.param (_,y) = _
    rw [chart t (win ht),hn]
    exact Prod.ext (congrArg (·+(ε*(y-1/2))*s) hx) (Prod.ext (by simpa using hy) (by simp))

end VerticalStrands

namespace TwistCylinder

private def lateTime (t : ℝ) := smoothTransition (4*t-3)

private def annularTurn (U : TwistCylinder) (J : SpaceIsotopy) (c : ℝ → Space) (x : ℝ × ℝ) :=
  J.forward (lateTime x.1,mix x.1 (c x.2) (U.standardProfile.extendTurn false (c x.2)))

private theorem smooth_annularTurn (U : TwistCylinder) (J : SpaceIsotopy) {c : ℝ → Space}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (U.annularTurn J c) :=
  J.smooth.comp ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
    (((contDiff_const.sub contDiff_fst).smul (hc.comp contDiff_snd)).add
      (contDiff_fst.smul ((U.standardProfile.smooth_extendTurn false).comp (hc.comp contDiff_snd)))))

private theorem annularTurn_derivatives (U : TwistCylinder) (J : SpaceIsotopy)
    {c : ℝ → Space} {z : ℝ → ℝ} {d : ℂ} {v : ℝ} (hz : ContDiff ℝ ∞ z) (mid : z v = U.midHeight)
    (loc : ∀ᶠ s in 𝓝 v, c s = (d.re,d.im,z s)) (inner : ‖d-U.center‖ < U.radius) :
    let D := d-U.center
    let k := (8*π/(U.top-U.bottom))/2
    deriv (fun t ↦ U.annularTurn J c (t,v)) (1/2) = (-2*D.re,-2*D.im,0) ∧
      deriv (fun s ↦ U.annularTurn J c (1/2,s)) v = (k*D.im*deriv z v,-k*D.re*deriv z v,deriv z v) := by
  have localEq (s) (hs : c s = (d.re,d.im,z s)) (t : ℝ) (ht : t < 3/4) :
      U.annularTurn J c (t,s) = U.strandMix (d-U.center) t (z s) := by
    have time : lateTime t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp only [annularTurn,time,J.start,hs]
    have inner' : ‖U.standardProfile.displacement (d.re,d.im,z s)‖ < U.standardProfile.radius := inner
    rw [U.standardProfile.extendTurn_inner false inner']
    exact U.mix_rotate_eq t (d.re,d.im,z s)
  constructor
  · have eq : (fun t ↦ U.annularTurn J c (t,v)) =ᶠ[𝓝 (1/2:ℝ)] fun t ↦
        U.strandMix (d-U.center) t U.midHeight := by
      filter_upwards [Iio_mem_nhds (by norm_num : (1/2:ℝ) < 3/4)] with t ht
      rw [localEq _ loc.self_of_nhds _ ht,mid]
    exact eq.deriv_eq.trans (U.deriv_strandMix_time ..)
  · have eq : (fun s ↦ U.annularTurn J c (1/2,s)) =ᶠ[𝓝 v] U.strandMix (d-U.center) (1/2) ∘ z :=
      loc.mono fun s hs ↦ localEq s hs _ (by norm_num)
    have d' := U.hasDerivAt_strandMix_height (d-U.center)
    dsimp only at d'
    rw [← mid] at d'
    rw [eq.deriv_eq,(d'.hasFDerivAt.comp_hasDerivAt v (hz.differentiable (by simp) v).hasDerivAt).deriv]
    ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply,mul_comm]

end TwistCylinder

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

/-- Turning a framed annular chart through the cylinder adds the square
of the signed number of passages to its absolute self-linking. The new
integer is the prescribed framing of the corresponding component. -/
theorem hasLinkingNumber_turned_annulus (i : Fin m) (A B : Annulus)
    (aCore : ∀ t, A.param (t/(2*π),1/2) = P.link.curve i t)
    (bCore : ∀ t, B.param (t/(2*π),1/2) = Q.link.curve (h.components i.succ) t)
    (old : (A.parallelCurve 1).HasLinkingNumber (A.parallelCurve 0) (P.link.framing i))
    (inner : ∀ x ∈ A.support ∩ h.cylinder.window, ‖h.cylinder.displacement x‖ < h.cylinder.radius)
    (replace : ∀ u ∈ unitSquare, h.cylinder.replaces (A.param u) (B.param u))
    {ε : ℝ} (chart : ∀ t, P.link.curve i t ∈ h.cylinder.window → ∀ y : ℝ,
      A.param (t/(2*π),y) = P.link.curve i t + (ε*(y-1/2)) •
        (-(deriv (P.link.plane i) t).im / ‖deriv (P.link.plane i) t‖,0,
          (deriv (P.link.plane i) t).re / ‖deriv (P.link.plane i) t‖)) :
    (B.parallelCurve 1).HasLinkingNumber (B.parallelCurve 0) (Q.link.framing (h.components i.succ)) := by
  classical
  let U := h.cylinder
  let V := h.strands
  obtain ⟨r,lt,fiber,localR⟩ := V.exists_parallel_level i A aCore chart
  let v (a : V.ComponentStrand i) := (V.middleParameter a.val).2.val
  let z (t : ℝ) := (P.link.curve i t).2.2
  choose dR locR using localR
  let c := A.radianCircle
  change ∀ a, ∀ᶠ t in 𝓝 (v a), c r t = ((dR a).re,(dR a).im,z t) at locR
  have dom (w : Level) (u : ℝ) : c w u ∈ U.turnDomain := by
    by_cases hw : c w u ∈ U.window
    · exact .inl (inner _ ⟨A.range_parallelCurve_subset w (mem_range_self (u/(2*π))),hw⟩)
    · exact .inr hw
  obtain ⟨J,matchJ⟩ := U.exists_standard_to_actual
  let f (w : Level) := U.annularTurn J (c w)
  have sm (w : Level) : ContDiff ℝ ∞ (f w) := U.smooth_annularTurn J (A.smooth.comp ((contDiff_id.div_const _).prodMk contDiff_const))
  have per (w : Level) (t : ℝ) : Periodic (fun u ↦ f w (t,u)) (2*π) := fun u ↦ by
    simp only [f,TwistCylinder.annularTurn,c,A.periodic_radianCircle w u]
  have start (w : Level) (u : ℝ) : f w (0,u) = c w u := by
    have tm : TwistCylinder.lateTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    simp [f,TwistCylinder.annularTurn,tm,mix,J.start]
  have finish (w : Level) (u : ℝ) : f w (1,u) = B.radianCircle w u := by
    have rel : U.replaces (c w u) (B.radianCircle w u) := by
      let t := toIcoMod zero_lt_one 0 (u/(2*π))
      have ht : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _)
      have shift (D : Annulus) : D.param (t,w.val) = D.radianCircle w u := (D.periodic _ w.property).sub_zsmul_eq _
      change U.replaces (A.radianCircle w u) _
      rw [← shift A,← shift B]
      exact replace _ ⟨ht,w.property⟩
    have tm : TwistCylinder.lateTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    simp only [f,TwistCylinder.annularTurn,tm,mix,sub_self,zero_smul,one_smul,zero_add,matchJ _ (dom w u)]
    have act := U.replaces_extendTurn (dom w u)
    by_cases hw : c w u ∈ U.window
    · exact (act.1 hw).trans (rel.1 hw).symm
    · exact (act.2 hw).trans (rel.2 hw).symm
  have apart (u t : ℝ) : c midLevel u ≠ c r t := fun e ↦
    disjoint_left.mp (Annulus.disjoint_parallelCurve (A := A) lt.ne') (mem_range_self (u/(2*π))) ⟨t/(2*π),e.symm⟩
  have core t : c midLevel t = P.link.curve i t := aCore t
  let point (a : V.ComponentStrand i × V.ComponentStrand i) : Fin 3 → ℝ := ![1/2,v a.1,v a.2]
  have oldFiber {t} (ht : t ∈ Ico 0 (2*π)) :
      (∃ a : V.ComponentStrand i, v a = t) ↔ c midLevel t ∈ U.middleDisk := by
    rw [core]; exact V.exists_componentStrand_iff ht
  have newFiber {t} (ht : t ∈ Ico 0 (2*π)) :
      (∃ a : V.ComponentStrand i, v a = t) ↔ c r t ∈ U.middleDisk :=
    (V.exists_componentStrand_iff ht).trans (fiber t ht).symm
  have roots (x : Fin 3 → ℝ) (ht : x 0 ∈ Icc (0:ℝ) 1) (hu : ∀ j : Fin 2, x j.succ ∈ Ico 0 (2*π)) :
      f midLevel (x 0,x 1) = f r (x 0,x 2) ↔ x ∈ range point := by
    let τ := TwistCylinder.lateTime (x 0)
    have inv := J.left_inv τ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
    have inj : Injective (fun p ↦ J.forward (τ,p)) := (show LeftInverse (fun p ↦ J.backward (τ,p)) _ from inv).injective
    change J.forward (τ,_) = J.forward (τ,_) ↔ _
    rw [show J.forward (τ,_) = J.forward (τ,_) ↔ _ from inj.eq_iff]
    rw [U.standardProfile.mix_eq_iff (U.standardProfile.replaces_extendTurn (dom midLevel _))
      (U.standardProfile.replaces_extendTurn (dom r _)) (apart _ _) ht]
    change (_ ∧ _ ∧ _ ∧ _ ∧ U.standardAngle _ = π) ↔ _
    rw [U.standardAngle_eq_pi_iff]
    constructor
    · rintro ⟨win,win',eq,half,mid⟩
      obtain ⟨a,ha⟩ := (oldFiber (hu 0)).mpr ⟨win,mid⟩
      obtain ⟨b,hb⟩ := (newFiber (hu 1)).mpr ⟨win',eq.symm.trans mid⟩
      exact ⟨(a,b),funext fun j ↦ by fin_cases j; exact half.symm; exact ha; exact hb⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      have ha := (oldFiber (V.middleParameter a.val).2.property).mp ⟨a,rfl⟩
      have hb := (newFiber (V.middleParameter b.val).2.property).mp ⟨b,rfl⟩
      exact ⟨ha.1,hb.1,ha.2.trans hb.2.symm,rfl,ha.2⟩
  let d (a : V.ComponentStrand i) := V.position a.val
  have loc (a : V.ComponentStrand i) : ∀ᶠ t in 𝓝 (v a), c midLevel t = ((d a).re,(d a).im,z t) := by
    filter_upwards [(V.tangent_middleParameter a).1] with t eq
    rw [core]
    have hx := congrArg Complex.re eq
    have hy := congrArg Complex.im eq
    exact Prod.ext hx (Prod.ext hy rfl)
  let dz (a : V.ComponentStrand i) := deriv z (v a)
  have mid a : z (v a) = U.midHeight := congrArg (fun p : Space ↦ p.2.2) (V.curve_middleParameter a)
  have nz a : dz a ≠ 0 := (V.tangent_middleParameter a).2
  have zsmooth : ContDiff ℝ ∞ z := (P.link.contDiff_curve i).snd.snd
  have innerR a : ‖dR a-U.center‖ < U.radius := by
    have hw := ((newFiber (V.middleParameter a.val).2.property).mp ⟨a,rfl⟩).1
    have hr : ‖U.displacement (c r (v a))‖ < U.radius := (dom r _).resolve_right fun n ↦ n hw
    rw [(locR a).self_of_nhds] at hr
    exact hr
  let k := (8*π/(U.top-U.bottom))/2
  have hk : 0 < k := by dsimp [k]; positivity [sub_pos.mpr U.height_pos]
  let mag (a b : V.ComponentStrand i) := ‖(d a-U.center)-(dR b-U.center)‖^2
  have positive (a b) : 0 < mag a b := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro eq
    have same : d a = dR b := sub_left_injective (sub_eq_zero.mp eq)
    apply apart (v a) (v b)
    rw [(loc a).self_of_nhds,(locR b).self_of_nhds,same,mid,mid]
  let det (x : Fin 3 → ℝ) := (fderiv ℝ (FramedLinkDiagram.homotopyDisplacement (f midLevel) (f r)) x).det
  have jac (a : V.ComponentStrand i × V.ComponentStrand i) : det (point a) =
      -2*k*mag a.1 a.2*dz a.1*dz a.2 := by
    obtain ⟨a₀,a₁⟩ := U.annularTurn_derivatives J zsmooth (mid a.1) (loc a.1)
      (show ‖d a.1-U.center‖ < U.radius by rw [← dist_eq_norm]; exact V.link_inside a.1.val)
    obtain ⟨b₀,b₁⟩ := U.annularTurn_derivatives J zsmooth (mid a.2) (locR a.2) (innerR a.2)
    unfold det
    rw [FramedLinkDiagram.det_homotopyDisplacement _ _ (sm _) (sm _)]
    change orientedVolume
      (deriv (fun t ↦ U.annularTurn J (c midLevel) (t,v a.1)) (1/2) -
        deriv (fun t ↦ U.annularTurn J (c r) (t,v a.2)) (1/2))
      (deriv (fun u ↦ U.annularTurn J (c midLevel) (1/2,u)) (v a.1))
      (-deriv (fun u ↦ U.annularTurn J (c r) (1/2,u)) (v a.2)) = _
    rw [a₀,a₁,b₀,b₁]
    exact twist_pair_volume ..
  have boundary (s : ℝ) : B.param (s,1/2) = Q.link.curve (h.components i.succ) (2*π*s) := by
    simpa only [mul_div_cancel_left₀ s two_pi_pos.ne'] using bCore (2*π*s)
  have link := Q.link.hasLinkingNumber_of_annular_coincidences _ A B boundary _ old (f midLevel) (f r)
    (sm _) (sm _) (per _) (per _) lt (start _) (start _) (finish _) (finish _) point
    (fun a b eq ↦ Prod.ext (V.middleParameter_injective (i := i) (congrFun eq 1))
      (V.middleParameter_injective (i := i) (congrFun eq 2)))
    (fun a ↦ ⟨show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num,fun j ↦ by
      fin_cases j; exact (V.middleParameter a.1.val).2.property; exact (V.middleParameter a.2.val).2.property⟩)
    roots (fun a ↦ by
      change det (point a) ≠ 0
      rw [jac]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne')
        (positive _ _).ne') (nz _)) (nz _))
  change (B.parallelCurve 1).HasLinkingNumber (B.parallelCurve 0) (P.link.framing i - ∑ a, if 0 < det (point a) then 1 else -1) at link
  rw [h.framings,h.meridian_linkingMatrix_eq_algebraicStrands]
  convert link using 2
  have count : (∑ a, if 0 < det (point a) then (1:ℤ) else -1) = -(V.algebraicStrands i)^2 := by
    rw [sq,VerticalStrands.algebraicStrands,Finset.sum_mul,← Finset.sum_neg_distrib,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [jac]
    change (if 0 < -2*k*mag a b*dz a*dz b then (1:ℤ) else -1) =
      -((if 0 < dz a then 1 else -1)*(if 0 < dz b then 1 else -1))
    have neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-2:ℝ) < 0) hk) (positive a b)
    rcases (nz a).lt_or_gt with na | pa <;> rcases (nz b).lt_or_gt with nb | pb
    · simp only [ite_eq_right na.not_gt,ite_eq_right nb.not_gt,ite_eq_right (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg na) nb).not_gt]; norm_num
    · simp only [ite_eq_right na.not_gt,ite_eq_left pb,ite_eq_left (mul_pos (mul_pos_of_neg_of_neg neg na) pb)]; norm_num
    · simp only [ite_eq_left pa,ite_eq_right nb.not_gt,ite_eq_left (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos neg pa) nb)]; norm_num
    · simp only [ite_eq_left pa,ite_eq_left pb,ite_eq_right (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg pa) pb).not_gt]; norm_num
  rw [count,sub_neg_eq_add]

end FennRourkeInsertion

end
end Turaev94.KirbyCalculus
