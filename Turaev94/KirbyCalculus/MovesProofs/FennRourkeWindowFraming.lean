/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.VerticalComponents
public import Turaev94.KirbyCalculus.InvarianceProofs.FramingLinkingNumber
import all Turaev94.KirbyCalculus.InvarianceProofs.FramedRibbonNeighborhood
import all Turaev94.KirbyCalculus.InvarianceProofs.TransverseFramings
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Turaev94.RibbonGraphs.CategoryLaws.IsotopyCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Framed annuli along the straight strands of an insertion

Choose a cut on each parametrized circle outside the cylinder. A smooth change
of its normal field places the prescribed framing turns away from the cylinder.
On each interior passage the interval across the ribbon is horizontal and has
constant width, including when the circle returns through another strand.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.VerticalStrands

open CategoryTheory RibbonGraphs Set Function Filter Real Topology
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {U : TwistCylinder} (V : VerticalStrands P U)

include V

private theorem exists_curve_outside_window (i : Fin m) : ∃ t, P.link.curve i t ∉ U.window := by
  by_contra! contained
  let f (t : ℝ) := (P.link.plane i t).re
  let g (t : ℝ) := (P.link.plane i t).im
  have hit (t : ℝ) : f t ∈ range (fun a ↦ (V.position a).re) := by
    obtain ⟨a,ha⟩ := (V.link_section _ (contained t)).mp
      (P.link.range_curve_subset_range_lifted i (mem_range_self t))
    exact ⟨a,(congrArg Complex.re ha).symm⟩
  have hp := (P.link.smooth_plane i).continuous
  obtain ⟨u,_,hu⟩ := exists_deriv_eq_zero two_pi_pos (Complex.continuous_im.comp hp).continuousOn
    (show g 0 = g (2*π) by simpa [g] using (congrArg Complex.im (P.link.periodic_plane i 0)).symm)
  let S := range (fun a ↦ (V.position a).re) \ {f u}
  have closed : IsClosed S := ((finite_range _).sdiff).isClosed
  have apart : f u ∉ S := fun h ↦ h.2 rfl
  have flat : f =ᶠ[𝓝 u] fun _ ↦ f u := by
    filter_upwards [(Complex.continuous_re.comp hp).continuousAt (closed.isOpen_compl.mem_nhds apart)] with t ht
    exact Classical.byContradiction fun ne ↦ ht ⟨hit t,ne⟩
  have deriv := ((P.link.smooth_plane i).differentiable (by simp) u).hasDerivAt
  apply P.link.regular i u
  exact Complex.ext (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt u deriv).deriv.symm.trans
    (flat.deriv_eq.trans (deriv_const ..)))) ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt u deriv).deriv.symm.trans hu)

private theorem exists_framing_phase (i : Fin m) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f (2*π) ∧
      ∀ t, P.link.curve i t ∈ U.window → ∃ j : ℤ, t - f t = j * (2*π) := by
  obtain ⟨cut,hcut⟩ := V.exists_curve_outside_window i
  let L := P.link.curve i
  have closed : IsClosed U.window :=
    (isClosed_le (show Continuous (fun p : Space ↦ ‖U.displacement p‖) by
      unfold TwistCylinder.displacement
      exact ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_fst.prodMk continuous_snd.fst)).sub continuous_const).norm) continuous_const).inter
      (isClosed_Icc.preimage continuous_snd.snd)
  let K := range L ∩ U.window
  obtain ⟨ρ,smooth,_,one,zero⟩ := exists_smooth_track_cutoff
    (show IsCompact K from (P.link.isCompact_range_curve i).inter_right closed)
    (isClosed_singleton (X := Space) (x := L cut)) (disjoint_singleton_right.mpr (fun h ↦ hcut h.2))
  let f (t : ℝ) := ρ (L t) * toIcoMod two_pi_pos cut t
  have sm := smooth.comp (P.link.contDiff_curve i)
  refine ⟨f,contDiff_iff_contDiffAt.mpr (fun t ↦ ?_),fun t ↦ ?_,fun t ht ↦ ?_⟩
  · by_cases e : t ≡ cut [PMOD (2*π)]
    · obtain ⟨j,eq⟩ := AddCommGroup.modEq_iff_eq_add_zsmul.mp e.symm
      have same : L t = L cut := by rw [eq]; exact (P.link.periodic_curve i).zsmul j cut
      have localZero := (zero (L t) (by simpa only [mem_singleton_iff] using same)).comp_tendsto
        ((P.link.contDiff_curve i).continuous.continuousAt (x := t))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [localZero] with x hx
      simp only [f,show ρ (L x) = 0 from hx,zero_mul]
    · apply (sm.contDiffAt.mul (contDiffAt_id.sub
        (contDiffAt_const (c := toIcoDiv two_pi_pos cut t • (2*π))))).congr_of_eventuallyEq
      filter_upwards [eventuallyEq_toIcoDiv_nhds two_pi_pos cut e] with x hx
      simp only [f,L,toIcoMod,hx,Function.comp_apply,id_eq]
  · simp only [f,L,P.link.periodic_curve i t,toIcoMod_periodic two_pi_pos cut t]
  · have atOne := (one (L t) ⟨mem_range_self t,ht⟩).eq_of_nhds
    refine ⟨toIcoDiv two_pi_pos cut t,?_⟩
    simp only [f,show ρ (L t) = 1 from atOne,one_mul,toIcoMod,zsmul_eq_mul,sub_sub_cancel]

private theorem exists_normal_homotopy (i : Fin m) (k : ℤ) :
    ∃ H : ℝ × ℝ → Space, ContDiff ℝ ∞ H ∧
      (∀ u, Periodic (fun t ↦ H (u,t)) (2*π)) ∧
      (∀ t, H (0,t) = P.link.ribbonDirection i k t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t (a : ℝ), H (u,t) ≠ a • deriv (P.link.curve i) t) ∧
      ∀ t, P.link.curve i t ∈ U.window →
        H (1,t) = ((-(deriv (P.link.plane i) t).im / ‖deriv (P.link.plane i) t‖),0,
          (deriv (P.link.plane i) t).re / ‖deriv (P.link.plane i) t‖) := by
  obtain ⟨f,hf,pf,turns⟩ := V.exists_framing_phase i
  let v := deriv (P.link.plane i)
  let θ (p : ℝ × ℝ) := (k : ℝ)*(p.2-p.1*f p.2)
  let w (p : ℝ × ℝ) := (1-p.1) + p.1 / ‖v p.2‖
  let H (p : ℝ × ℝ) : Space :=
    (-(v p.2).im * (w p * cos (θ p)), -sin (θ p), (v p.2).re * (w p * cos (θ p)))
  have hv : ContDiff ℝ ∞ v := (contDiff_infty_iff_deriv.mp (P.link.smooth_plane i)).2
  have ne (t) : v t ≠ 0 := P.link.regular i t
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (contDiff_snd.sub (contDiff_fst.mul (hf.comp contDiff_snd)))
  have hw : ContDiff ℝ ∞ w := (contDiff_const.sub contDiff_fst).add
    (contDiff_fst.div ((hv.norm ℝ ne).comp contDiff_snd) (fun p ↦ norm_ne_zero_iff.mpr (ne p.2)))
  have c := hw.mul (Real.contDiff_cos.comp hθ)
  have pv : Periodic v (2*π) := fun t ↦ by
    dsimp only [v]
    rw [← deriv_comp_add_const,funext (P.link.periodic_plane i)]
  refine ⟨H,(((Complex.imCLM.contDiff.comp (hv.comp contDiff_snd)).neg.mul c).prodMk
    ((Real.contDiff_sin.comp hθ).neg.prodMk ((Complex.reCLM.contDiff.comp (hv.comp contDiff_snd)).mul c))),
    fun u t ↦ ?_,fun t ↦ ?_,fun u hu t a ↦ ?_,fun t ht ↦ ?_⟩
  · have shift : θ (u,t+2*π) = θ (u,t) + k*(2*π) := by dsimp [θ]; rw [pf]; ring
    simp only [H,shift,w,pv t,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
  · simp [H,w,θ,v,LinkProjection.ribbonDirection]
  · have wp : 0 < w (u,t) := by
      by_cases uz : u = 0
      · simp [w,uz]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2)
          (div_pos (lt_of_le_of_ne hu.1 (Ne.symm uz)) (norm_pos_iff.mpr (ne t)))
    let z : ℂ := ⟨w (u,t)*cos (θ (u,t)),sin (θ (u,t))⟩
    have zn : z ≠ 0 := by
      intro h
      have hc : cos (θ (u,t)) = 0 := (mul_eq_zero.mp (congrArg Complex.re h)).resolve_left wp.ne'
      have hs : sin (θ (u,t)) = 0 := congrArg Complex.im h
      simpa [hc,hs] using sin_sq_add_cos_sq (θ (u,t))
    have tangent := ((P.link.smooth_plane i).differentiable (by simp) t).hasDerivAt
    have dh := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t tangent).prodMk
      (((P.link.smooth_depth i).differentiable (by simp) t).hasDerivAt.neg.prodMk
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t tangent))).deriv
    change deriv (P.link.curve i) t = ((v t).re,-deriv (P.link.depth i) t,(v t).im) at dh
    rw [dh]
    simpa only [H,z,LinkProjection.frameVector,mul_zero,zero_sub,neg_mul,zero_add] using
      LinkProjection.transverse_frameVector (ne t) (deriv (P.link.depth i) t) 0 zn a
  · obtain ⟨j,hj⟩ := turns t ht
    have angle : θ (1,t) = ((k*j : ℤ) : ℝ)*(2*π) := by
      simp only [θ,one_mul,hj,Int.cast_mul,mul_assoc]
    have hc : cos (θ (1,t)) = 1 := angle ▸ cos_int_mul_two_pi (k*j)
    have hs : sin (θ (1,t)) = 0 := angle ▸ (sin_periodic.int_mul_eq (k*j)).trans sin_zero
    simp [H,hc,hs,w,div_eq_mul_inv,v]

/-- Realize one prescribed framing in any open neighborhood of the core, with
unit blackboard normal on the whole part of the core inside the cylinder. -/
theorem exists_framed_annulus_in_window_neighborhood (i : Fin m) (O : Set Space) (op : IsOpen O)
    (inside : range (P.link.curve i) ⊆ O) :
    ∃ (A : Annulus) (ε : ℝ), 0 < ε ∧ A.increasing = true ∧ A.support ⊆ O ∧
      (∀ t, A.param (t/(2*π),1/2) = P.link.curve i t) ∧
      (A.parallelCurve 1).HasLinkingNumber (A.parallelCurve 0) (P.link.framing i) ∧
      ∀ t, P.link.curve i t ∈ U.window → ∀ y : ℝ,
        A.param (t/(2*π),y) = P.link.curve i t + (ε*(y-1/2)) •
          (-(deriv (P.link.plane i) t).im / ‖deriv (P.link.plane i) t‖,0,
            (deriv (P.link.plane i) t).re / ‖deriv (P.link.plane i) t‖) := by
  let L := P.link
  let k := L.framing i - L.writhe i
  obtain ⟨H,sm,per,start,transv,last⟩ := V.exists_normal_homotopy i k
  let E (p : ℝ × ℝ × ℝ) := L.curve i (2*π*p.2.1) + p.2.2 • H (p.1,2*π*p.2.1)
  have smooth : ContDiff ℝ ∞ E := ((L.contDiff_curve i).comp (contDiff_const.mul contDiff_snd.fst)).add
    (contDiff_snd.snd.smul (sm.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd.fst))))
  have emb : InjOn (fun s : ℝ ↦ L.curve i (2*π*s)) (Ico 0 1) := by
    intro s hs t ht eq
    have scale (x : ℝ) (hx : x ∈ Ico 0 1) : 2*π*x ∈ Ico 0 (2*π) :=
      ⟨mul_nonneg two_pi_pos.le hx.1,mul_lt_of_lt_one_right two_pi_pos hx.2⟩
    have same := L.embedded (a₁ := (i,⟨_,scale _ hs⟩)) (a₂ := (i,⟨_,scale _ ht⟩)) eq
    exact mul_left_cancel₀ two_pi_pos.ne' (congrArg (fun z : LinkParameter m ↦ z.2.val) same)
  obtain ⟨ε,pos,all⟩ := exists_uniform_annulus_width E smooth
    (fun u _ y _ s ↦ by simp only [E,mul_add,mul_one,L.periodic_curve i _,per u _])
    (fun _ _ ↦ by simpa only [E,zero_smul,add_zero] using emb)
    (fun u hu s _ ↦ L.injective_fderiv_linearStrip i (fun t ↦ H (u,t))
      (sm.comp (contDiff_const.prodMk contDiff_id)) (transv u hu) s)
    O op (fun _ _ s _ ↦ by simpa only [E,zero_smul,add_zero] using inside (mem_range_self (2*π*s)))
  choose A dir sub chart using all ε pos le_rfl
  let hom (r : Icc (0 : ℝ) 1) : (A 0 |>.parallelCurve r).Homotopy (A 1 |>.parallelCurve r) := {
    point := fun p ↦ E (p.1,p.2,ε*(r.val-1/2))
    smooth := smooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    periodic := fun u s ↦ by simp only [E,mul_add,mul_one,L.periodic_curve i _,per u _]
    start := fun s ↦ (chart 0 (s,r.val)).symm
    finish := fun s ↦ (chart 1 (s,r.val)).symm }
  have move : (A 0 |>.parallelCurve 1).LinkHomotopic (A 0 |>.parallelCurve 0)
      (A 1 |>.parallelCurve 1) (A 1 |>.parallelCurve 0) := by
    refine ⟨hom 1,hom 0,fun t ht ↦ ?_⟩
    have atLevel (r : Icc (0 : ℝ) 1) :
        (fun s ↦ (hom r).point (t,s)) = ((A ⟨t,ht⟩).parallelCurve r).point :=
      funext fun s ↦ (chart ⟨t,ht⟩ (s,r.val)).symm
    rw [atLevel,atLevel]
    exact Annulus.disjoint_parallelCurve one_ne_zero
  have old (p : ℝ × ℝ) : (A 0).param p = SpaceIsotopy.refl.forward
      (1,L.ribbonStrip i k (p.1,ε*(p.2-1/2))) := by
    rw [chart]
    exact congrArg (fun v ↦ L.curve i (2*π*p.1) + (ε*(p.2-1/2)) • v) (start _)
  have cancel (t : ℝ) : 2*π*(t/(2*π)) = t := by field_simp
  refine ⟨A 1,ε,pos,dir _,sub _,fun t ↦ ?_,(move.hasLinkingNumber_iff _).mp
    (L.hasLinkingNumber_transported_strip i (A 0) SpaceIsotopy.refl pos old 1 0 zero_lt_one),
    fun t ht y ↦ ?_⟩
  · simp [chart,E,cancel,L]
  · simp only [chart,E,cancel,Set.Icc.coe_one,last t ht]
    rfl

/-- Disjoint annuli realize the absolute component framings. At every interior
passage of a surgery core through the cylinder the cross section of its annulus
is an interval of constant width on the horizontal blackboard normal. -/
theorem exists_disjoint_framed_annuli_horizontal :
    ∃ (A : Fin m → Annulus) (ε : Fin m → ℝ),
      Pairwise (fun i j ↦ Disjoint (A i).support (A j).support) ∧
      ∀ i, 0 < ε i ∧ (A i).increasing = true ∧ Disjoint (A i).support P.graph.surface.support ∧
        (∀ t, (A i).param (t/(2*π),1/2) = P.link.curve i t) ∧
        ((A i).parallelCurve 1).HasLinkingNumber ((A i).parallelCurve 0) (P.link.framing i) ∧
        ∀ t, P.link.curve i t ∈ U.window → (P.link.curve i t).2.2 ∈ Ioo U.bottom U.top →
          ∃ s : ℝ, |s| = 1 ∧ ∀ y : ℝ, (A i).param (t/(2*π),y) =
            P.link.curve i t + (ε i*(y-1/2)) • (s,0,0) := by
  obtain ⟨O,hO,disj⟩ := P.exists_disjoint_component_neighborhoods
  choose A ε pos inc sub core lk chart using
    fun i ↦ V.exists_framed_annulus_in_window_neighborhood i (O i) (hO i).1 (hO i).2.1
  refine ⟨A,ε,fun i j ne ↦ (disj ne).mono (sub i) (sub j),fun i ↦
    ⟨pos i,inc i,(hO i).2.2.mono_left (sub i),core i,lk i,?_⟩⟩
  intro t ht hz
  obtain ⟨a,ha⟩ := (V.link_section _ ht).mp (P.link.range_curve_subset_range_lifted i (mem_range_self t))
  obtain ⟨flat,_⟩ := V.eventually_eq_position_and_deriv_height_ne i t a ha hz
  let v := deriv (P.link.plane i) t
  have re : v.re = 0 := by
    have constant : (fun u ↦ (P.link.plane i u).re) =ᶠ[𝓝 t] fun _ ↦ (V.position a).re :=
      flat.mono fun _ h ↦ by
        have hx := congrArg Complex.re h
        exact hx
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((P.link.smooth_plane i).differentiable (by simp) t).hasDerivAt).deriv.symm.trans
      (constant.deriv_eq.trans (deriv_const ..))
  have norm_eq : ‖v‖ = |v.im| := by
    have := Complex.sq_norm v
    rw [Complex.normSq_apply,re] at this
    nlinarith [sq_abs v.im,norm_nonneg v,abs_nonneg v.im]
  refine ⟨-v.im / ‖v‖,?_,fun y ↦ ?_⟩
  · rw [abs_div,abs_neg,abs_of_nonneg (norm_nonneg _),← norm_eq,div_self (norm_ne_zero_iff.mpr (P.link.regular i t))]
  · simpa only [← show v = deriv (P.link.plane i) t from rfl,re,zero_div] using chart i t ht y

end Turaev94.KirbyCalculus.VerticalStrands
