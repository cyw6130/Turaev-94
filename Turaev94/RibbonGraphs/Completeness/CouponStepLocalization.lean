/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponStepFrames
import Turaev94.RibbonGraphs.CategoryLaws.SmallIsotopy
import Turaev94.RibbonGraphs.CategoryLaws.IsotopyCutoff
import Turaev94.RibbonGraphs.StandardPosition.CouponContacts
import Turaev94.RibbonGraphs.Completeness.CouponLocalization
import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsRepresentative
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Following the coupon germs throughout a localized movie

A finite product of short cutoff displacements follows a moving compact set
at every time of a common smooth reparametrization. Its inverse cancels the
motion near the material coupons throughout the residual movie.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory
open scoped Topology ContDiff

private theorem exists_displacement_family (g : ℝ → Space → Space) (sm : ContDiff ℝ ∞ (uncurry g))
    (start : ∀ p, g 0 p = 0)
    (small : ∀ t p, ‖fderiv ℝ (g t) p‖ ≤ 1/2)
    (off : ∀ t p, p.2.2 ∉ Ioo (0 : ℝ) 1 → g t p = 0) :
    ∃ J : AmbientIsotopy, ∀ t p, J.timeMap t p = p + g t p := by
  let F (t : ℝ) (p : Space) := p + g t p
  have smooth : ContDiff ℝ ∞ (uncurry F) := contDiff_snd.add sm
  have sg (t : ℝ) : ContDiff ℝ ∞ (g t) := sm.comp (contDiff_const.prodMk contDiff_id)
  have atBoundary (t) (p : Space) (hp : p.2.2 = 0 ∨ p.2.2 = 1) : g t p = 0 :=
    off t p (fun mem ↦ hp.elim (fun e ↦ mem.1.ne e.symm) (fun e ↦ mem.2.ne e))
  choose J endJ _ using fun t ↦ exists_ambientIsotopy_of_small_displacement (g t) (sg t) (small t) (atBoundary t)
  have forward (t : ℝ) (p : Space) : (J t).endpoint p = F t p := endJ t p
  have inside (t : ℝ) (p : Space) (hp : p ∈ slab) : F t p ∈ slab :=
    forward t p ▸ (J t).maps_slab 1 ⟨zero_le_one,le_rfl⟩ hp
  have outside (t : ℝ) (p : Space) (hp : p ∉ slab) : F t p = p :=
    by simp [F,off t p (fun h ↦ hp (Ioo_subset_Icc_self h))]
  have bij (t : ℝ) : Bijective (F t) := by
    constructor
    · intro p q h
      by_cases hp : p ∈ slab <;> by_cases hq : q ∈ slab
      · exact (J t).leftInvOn_endpoint.injOn hp hq ((forward t p).trans (h.trans (forward t q).symm))
      · exact (hq ((h.trans (outside t q hq)) ▸ inside t p hp)).elim
      · exact (hp ((h.symm.trans (outside t p hp)) ▸ inside t q hq)).elim
      · exact (outside t p hp).symm.trans (h.trans (outside t q hq))
    · intro p
      by_cases hp : p ∈ slab
      · exact ⟨_,(forward t _).symm.trans ((J t).right_inv 1 ⟨zero_le_one,le_rfl⟩ p hp)⟩
      · exact ⟨p,outside t p hp⟩
  let inv (q : ℝ × Space) := invFun (F q.1) q.2
  have right (t) (x) : F t (inv (t,x)) = x := rightInverse_invFun (bij t).surjective x
  have invSmooth : ContDiff ℝ ∞ inv := by
    let H (q : (ℝ × Space) × Space) := F q.1.1 q.2 - q.1.2
    have sh : ContDiff ℝ ∞ H := (smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
    apply contDiff_iff_contDiffAt.mpr
    intro q
    let u := (q,inv q)
    let A := fderiv ℝ H u ∘L ContinuousLinearMap.inr ℝ (ℝ × Space) Space
    have dh : HasFDerivAt (fun y ↦ H (q,y)) A (inv q) :=
      (sh.differentiable (by decide) u).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
    have df := ((hasFDerivAt_id (inv q)).add ((sg q.1).differentiable (by decide) _).hasFDerivAt).sub_const q.2
    have eq : A = ContinuousLinearMap.id ℝ Space + fderiv ℝ (g q.1) (inv q) := dh.unique df
    have inject : Injective A := by
      apply (injective_iff_map_eq_zero A).mpr
      intro v hv
      rw [eq] at hv
      have e : v + fderiv ℝ (g q.1) (inv q) v = 0 := hv
      have bound := (fderiv ℝ (g q.1) (inv q)).le_opNorm v
      have le := mul_le_mul_of_nonneg_right (small q.1 (inv q)) (norm_nonneg v)
      have n := congrArg norm (eq_neg_of_add_eq_zero_left e)
      rw [norm_neg] at n
      exact norm_eq_zero.mp (by linarith only [n,bound,le,norm_nonneg v])
    have iso : A.IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap inject).toContinuousLinearEquiv,rfl⟩
    apply (sh.contDiffAt.contDiffAt_implicitFunction (by decide) iso).congr_of_eventuallyEq
    filter_upwards [sh.contDiffAt.eventually_apply_implicitFunction (by decide) iso] with y hy
    apply (bij y.1).injective
    have hu : H u = 0 := sub_eq_zero.mpr (right q.1 q.2)
    exact (right y.1 y.2).trans (sub_eq_zero.mp (hy.trans hu)).symm
  refine ⟨{
    forward := uncurry F
    backward := inv
    smooth := smooth
    smooth_inv := invSmooth
    maps_slab := fun t _ p hp ↦ inside t p hp
    inv_maps_slab := fun t _ p hp ↦ by
      by_contra h
      have eq : inv (t,p) = p := (outside t _ h).symm.trans (right t p)
      apply h
      change inv (t,p) ∈ slab
      rwa [eq]
    left_inv := fun t _ p _ ↦ leftInverse_invFun (bij t).injective p
    right_inv := fun t _ p _ ↦ right t p
    start := fun p _ ↦ by simp [uncurry,F,start]
    fixed := fun t _ p hp ↦ by simp [uncurry,F,atBoundary t p hp]
    },fun _ _ ↦ rfl⟩

namespace AmbientIsotopy

/-- Follow the entire moving germ on a compact set after a smooth time change,
with stationary complement of any prescribed open neighborhood of its track
in the open slab. -/
theorem exists_localized_time_germs (I : AmbientIsotopy) {K U : Set Space}
    (compact : IsCompact K) (op : IsOpen U) (track : I.track K ⊆ U)
    (inner : ∀ p ∈ U, p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ L : AmbientIsotopy, (∀ t p, p ∉ U → L.timeMap t p = p) ∧
      ∀ t p, p ∈ K → L.timeMap t =ᶠ[𝓝[slab] p] I.timeMap (Real.smoothTransition t) := by
  obtain ⟨ρ,sρ,cρ,onρ,offρ⟩ := exists_smooth_track_cutoff (I.isCompact_track compact)
    op.isClosed_compl (disjoint_compl_right_iff_subset.mpr track)
  obtain ⟨δ,pos,bound⟩ := I.exists_cutoffDisplacement_bound sρ cρ
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have npos : (0 : ℝ) < N := (one_div_pos.mpr pos).trans hN
  let time (j : ℕ) (t : ℝ) := ((j : ℝ)/N)*Real.smoothTransition t
  have ht (j : ℕ) (hj : j ≤ N) (t : ℝ) : time j t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) npos.le) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) ((div_le_one npos).mpr (by exact_mod_cast hj))).trans
        (Real.smoothTransition.le_one _)⟩
  have step (j : ℕ) (hj : j+1 ≤ N) :
      ∃ E : AmbientIsotopy, (∀ t p, p ∉ U → E.timeMap t p = p) ∧
        ∀ t p, p ∈ K → E.timeMap t ∘ I.timeMap (time j t) =ᶠ[𝓝[slab] p] I.timeMap (time (j+1) t) := by
    let g (t : ℝ) := I.cutoffDisplacement ρ (time j t) (time (j+1) t)
    have sm (k : ℕ) : ContDiff ℝ ∞ (time k) := contDiff_const.mul Real.smoothTransition.contDiff
    have sg : ContDiff ℝ ∞ (uncurry g) := (I.smooth_cutoffDisplacement sρ).comp
      (((sm j).comp contDiff_fst).prodMk ((sm _).comp contDiff_fst) |>.prodMk contDiff_snd)
    have small (t) := bound _ (ht j (Nat.le_of_succ_le hj) t) _ (ht (j+1) hj t)
    have ds (t) : dist (time (j+1) t) (time j t) < δ := by
      rw [Real.dist_eq,show time (j+1) t-time j t = (Real.smoothTransition t : ℝ)/N by
        simp only [time,Nat.cast_succ]; ring,abs_of_nonneg (div_nonneg (Real.smoothTransition.nonneg _) npos.le)]
      exact ((div_le_div_iff_of_pos_right npos).mpr (Real.smoothTransition.le_one _)).trans_lt
        ((div_lt_iff₀ npos).mpr (by simpa [mul_comm] using (div_lt_iff₀ pos).mp hN))
    have zero (t) (p) (hp : p ∉ U) : g t p = 0 := by
      simp [g,cutoffDisplacement,(offρ p hp).eq_of_nhds]
    obtain ⟨E,action⟩ := exists_displacement_family g sg (fun p ↦ by simp [g,time,cutoffDisplacement])
      (fun t ↦ small t (ds t)) (fun t p h ↦ zero t p (fun hp ↦ h (inner p hp)))
    refine ⟨E,fun t p hp ↦ (action t p).trans (by rw [zero t p hp,add_zero]),?_⟩
    intro t p hp
    let s := time j t
    have hs := ht j (Nat.le_of_succ_le hj) t
    have mem : I.timeMap s p ∈ I.track K := ⟨(s,p),⟨hs,hp⟩,rfl⟩
    have neigh := ((onρ _ mem).comp_tendsto (I.contDiff_timeMap s).continuous.continuousAt).filter_mono (nhdsWithin_le_nhds (s := slab))
    filter_upwards [neigh,self_mem_nhdsWithin] with x hx hin
    change E.timeMap t (I.timeMap s x) = _
    rw [action]
    change I.forward (s,x) + ρ (I.forward (s,x)) •
      (I.forward (time (j+1) t,I.backward (s,I.forward (s,x))) - I.forward (s,I.backward (s,I.forward (s,x)))) = _
    rw [show ρ (I.forward (s,x)) = 1 from hx,I.left_inv s hs x hin,one_smul,add_sub_cancel]
    rfl
  have build (j : ℕ) (hj : j ≤ N) : ∃ L : AmbientIsotopy, (∀ t p, p ∉ U → L.timeMap t p = p) ∧
      ∀ t p, p ∈ K → L.timeMap t =ᶠ[𝓝[slab] p] I.timeMap (time j t) := by
    induction j with
    | zero =>
      refine ⟨refl,fun _ _ _ ↦ rfl,fun t p _ ↦ ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      change x = I.timeMap (time 0 t) x
      rw [show time 0 t = 0 by simp [time]]
      exact (I.start x hx).symm
    | succ j ih =>
      obtain ⟨L,out,follow⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨E,outE,move⟩ := step j hj
      refine ⟨L.trans E,?_,fun t p hp ↦ ((follow t p hp).fun_comp (E.timeMap t)).trans (move t p hp)⟩
      intro t p hp
      exact (congrArg (E.timeMap t) (out t p hp)).trans (outE t p hp)
  obtain ⟨L,out,follow⟩ := build N le_rfl
  exact ⟨L,out,fun t p hp ↦ by simpa only [time,div_self npos.ne',one_mul] using follow t p hp⟩

/-- Smoothly reparametrize the movie by the transition function on the unit interval. -/
private noncomputable def eased (I : AmbientIsotopy) : AmbientIsotopy where
  forward q := I.forward (Real.smoothTransition q.1,q.2)
  backward q := I.backward (Real.smoothTransition q.1,q.2)
  smooth := I.smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  smooth_inv := I.smooth_inv.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  maps_slab t _ := I.maps_slab _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  inv_maps_slab t _ := I.inv_maps_slab _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  left_inv t _ := I.left_inv _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  right_inv t _ := I.right_inv _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
  start p hp := by simpa using I.start p hp
  fixed t _ := I.fixed _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩

end AmbientIsotopy

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t} {I : AmbientIsotopy}

/-- Factor a matched movie at all times into a residual motion fixing every
coupon germ and a motion supported in the prescribed coupon-track neighborhood.
The target of the residual matching retains the starting frames, marked bases
and orientations, including with independently parametrized target coupons. -/
theorem ColoredMatching.exists_fixed_coupon_movie (m : ColoredMatching I G H)
    (D : StandardProjection G) {U : Set Space} (op : IsOpen U)
    (contains : I.track (⋃ q, (G.surface.coupon q).support) ⊆ U) :
    ∃ (L R : AmbientIsotopy) (hc : L.symm.FixesCollars)
      (residual : ColoredMatching R G (H.moved L.symm hc)), residual.coupons = m.coupons ∧
      (∀ t p, p ∉ U → L.timeMap t p = p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ slab,
        L.timeMap t (R.timeMap t p) = I.timeMap (Real.smoothTransition t) p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q p, p ∈ (G.surface.coupon q).support → R.timeMap t =ᶠ[𝓝 p] id) ∧
      (∀ q, (D.frame q).Realizes ((H.moved L.symm hc).surface.coupon (m.coupons q)) ∧
        ((H.moved L.symm hc).surface.coupon (m.coupons q)).IsBlackboard) := by
  let K := ⋃ q, (G.surface.coupon q).support
  have cp : IsCompact K := isCompact_iUnion fun q ↦ (G.surface.coupon q).isCompact_support
  let V := {p : Space | p.2.2 ∈ Ioo (0:ℝ) 1}
  have vo : IsOpen V := isOpen_Ioo.preimage continuous_snd.snd
  have sub : I.track K ⊆ U ∩ V := by
    intro p hp
    refine ⟨contains hp,?_⟩
    obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    exact I.height_mem_Ioo ht (G.surface.coupon_interior q hq)
  obtain ⟨T,hT,small,large⟩ := exists_compact_between (I.isCompact_track cp) (op.inter vo) sub
  obtain ⟨L,out,germ⟩ := I.exists_localized_time_germs cp isOpen_interior small
    (fun _ hp ↦ (large (interior_subset hp)).2)
  have hc := AmbientIsotopy.fixesCollars_of_eqOn_compl (J := L.symm) hT (fun _ h ↦ (large h).2)
    (fun p hp outside ↦ by
      have eq := out 1 p (fun h ↦ outside (interior_subset h))
      simpa only [show L.endpoint p = p from eq] using L.leftInvOn_endpoint hp)
  let R := I.eased.trans L.symm
  have reparam : I.eased.endpoint = I.endpoint := by funext p; simp [AmbientIsotopy.eased,AmbientIsotopy.endpoint]
  let residual := (m.trans (H.matching_moved L.symm hc))
  have endR : R.endpoint = (I.trans L.symm).endpoint := funext fun p ↦ congrArg L.symm.endpoint (congrFun reparam p)
  have tanR : R.tangentEndpoint = (I.trans L.symm).tangentEndpoint :=
    congrArg (fun f : Space → Space ↦ fun x : Space × Space ↦ (f x.1, fderiv ℝ f x.1 x.2)) endR
  let matchR : ColoredMatching R G (H.moved L.symm hc) := {
    residual with
    band_surface i := by simpa only [tanR] using residual.band_surface i
    band_bases i := by simpa only [endR] using residual.band_bases i
    annulus_surface i := by simpa only [tanR] using residual.annulus_surface i
    annulus_direction i := by simpa only [endR] using residual.annulus_direction i
    coupon_surface i := by simpa only [tanR] using residual.coupon_surface i
    coupon_bases i := by simpa only [endR] using residual.coupon_bases i
    coupon_attachments i := by simpa only [endR] using residual.coupon_attachments i }
  have fix (t : ℝ) (ht : t ∈ Icc 0 1) q p (hp : p ∈ (G.surface.coupon q).support) :
      R.timeMap t =ᶠ[𝓝 p] id := by
    have nb : slab ∈ 𝓝 p := mem_of_superset (vo.mem_nhds (G.surface.coupon_interior q hp))
      (fun _ hx ↦ Ioo_subset_Icc_self hx)
    have near := germ t p (mem_iUnion.mpr ⟨q,hp⟩)
    rw [nhdsWithin_eq_nhds.mpr nb] at near
    filter_upwards [near,nb] with x hx hs
    change L.backward (t,I.timeMap (Real.smoothTransition t) x) = x
    rw [← hx]
    exact L.left_inv t ht x hs
  refine ⟨L,R,hc,matchR,rfl,fun t p hp ↦ out t p (fun h ↦ hp (large (interior_subset h)).1),
    ?_,fix,fun q ↦ matchR.coupon_frame_of_fixed_germ q (D.flat q) (D.coupon_blackboard q)
      (fix 1 ⟨zero_le_one,le_rfl⟩ q)⟩
  intro t ht p hp
  exact L.right_inv t ht _ (I.maps_slab _ ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩ hp)

end Turaev94.RibbonGraphs
