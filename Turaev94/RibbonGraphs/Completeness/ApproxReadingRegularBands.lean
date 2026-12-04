/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CoreSlicing
import Turaev94.RibbonGraphs.Completeness.RegularReading
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Exact reading near an event-free band diagram

The compact projected bands are pairwise separated and their vertical velocities
are bounded away from zero. Both clearances survive small changes in core
position and velocity. Ambient thinning then gives a slicing with the original word.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set Filter CategoryTheory
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem band_clearance (d : D.SlicedProjection) (none : ∀ e : Event G, ¬ e.Occurs) :
    let f := fun (i : Fin G.surface.bands) ↦ G.surface.projectedCore (.inl i)
    ∃ ε > (0 : ℝ), (∀ i u, u ∈ Icc (0:ℝ) 1 → ε < ‖(deriv (f i) u).2‖) ∧
      ∀ i j, i ≠ j → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, 2*ε < dist (f i u) (f j v) := by
  let U := Icc (0:ℝ) 1
  let f (i : Fin G.surface.bands) := G.surface.projectedCore (.inl i)
  have velocity : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i u, u ∈ U → ε < ‖(deriv (f i) u).2‖ := by
    apply eventually_all.mpr
    intro i
    have cn := ((G.surface.contDiff_projectedCore (.inl i)).continuous_deriv (by decide)).snd.norm
    obtain ⟨k,hk,bound⟩ := isCompact_Icc.exists_forall_le' (a := (0:ℝ)) cn.continuousOn
      (fun u hu ↦ by
        let p : G.surface.CorePoint := ⟨.inl i,u,hu⟩
        apply norm_pos_iff.mpr
        intro zero
        exact (d.generic.critical_extremum p zero).elim (none (.minimum p)) (none (.maximum p)))
    exact (eventually_lt_nhds hk).mono fun _ h u hu ↦ h.trans_le (bound u hu)
  have separation : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i j, i ≠ j → ∀ u ∈ U, ∀ v ∈ U,
      2*ε < dist (f i u) (f j v) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
    have cn : Continuous (fun a : ℝ × ℝ ↦ dist (f i a.1) (f j a.2)) :=
      ((G.surface.contDiff_projectedCore (.inl i)).continuous.comp continuous_fst).dist
        ((G.surface.contDiff_projectedCore (.inl j)).continuous.comp continuous_snd)
    obtain ⟨k,hk,bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
      (a := (0:ℝ)) cn.continuousOn (fun a ha ↦ by
        apply dist_pos.mpr
        intro loc
        let p : G.surface.CorePoint := ⟨.inl i,a.1,ha.1⟩
        let q : G.surface.CorePoint := ⟨.inl j,a.2,ha.2⟩
        have ne : p ≠ q := fun h ↦ eq (Sum.inl.inj (congrArg Sigma.fst h))
        rcases lt_or_gt_of_ne (D.separated_depth p q ne loc) with h | h
        · exact none (.crossing p q) ⟨loc,h⟩
        · exact none (.crossing q p) ⟨loc.symm,h⟩)
    filter_upwards [eventually_lt_nhds (half_pos hk)] with ε small _ u hu v hv
    exact (show 2*ε < k by linarith only [small]).trans_le (bound (u,v) ⟨hu,hv⟩)
  have positive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (positive.and
    ((velocity.and separation).filter_mono nhdsWithin_le_nhds)).exists

/-- A single tolerance for an event-free sliced projection works for every
positive-core-framed band replacement. The resulting slicing has precisely the
original word and retains all replacement cores after thinning. -/
theorem SlicedProjection.exists_readWord_eq_of_close_event_free_bands
    (d : D.SlicedProjection) (empty : d.slices.events = []) :
    ∃ ε > (0 : ℝ), ∀ (H : ColoredRibbonSurface C s t)
      (_ : H.surface.coupons = 0) (_ : H.surface.annuli = 0)
      (e : Fin H.surface.bands ≃ Fin G.surface.bands),
      (∀ i u, u ∈ Icc (0:ℝ) 1 → 0 < projectedJacobian (H.surface.strandPatch i).param
        (H.surface.strandCenter i u)) →
      (∀ i u, u ∈ Icc (0:ℝ) 1 → let g := H.surface.projectedCore (.inl i)
                                 let f := G.surface.projectedCore (.inl (e i))
                                 dist (g u) (f u) < ε ∧ ‖deriv g u - deriv f u‖ < ε) →
      ∃ (I : AmbientIsotopy) (hi : I.FixesCollars) (E : StandardProjection (H.moved I hi))
        (d' : E.SlicedProjection), d'.readWord = d.readWord ∧
        ∀ i u, H.surface.AdmissibleParameter i u →
          (H.moved I hi).surface.coreCurve i u = H.surface.coreCurve i u := by
  have none (a : Event G) : ¬ a.Occurs := by
    intro h
    have mem := (d.complete a).mpr h
    rw [empty] at mem
    exact List.not_mem_nil mem
  obtain ⟨ε,hε,velocity,separation⟩ := band_clearance d none
  refine ⟨ε,hε,?_⟩
  intro H cq an e width close
  have noCoupon (q : Fin H.surface.coupons) : False := Nat.not_lt_zero _ (q.isLt.trans_eq cq)
  have noAnnulus (a : Fin H.surface.annuli) : False := Nat.not_lt_zero _ (a.isLt.trans_eq an)
  let g (i : Fin H.surface.bands) := H.surface.projectedCore (.inl i)
  have reg (p : H.surface.CorePoint) : (H.surface.tangent p).2 ≠ 0 := by
    obtain ⟨i|a,u⟩ := p
    · intro zero
      have est := (norm_snd_le _).trans_lt (close i u.val u.property).2
      change (deriv (g i) u.val).2 = 0 at zero
      change ‖(deriv (g i) u.val).2 - _‖ < ε at est
      rw [zero, zero_sub, norm_neg] at est
      exact est.asymm (velocity (e i) u.val u.property)
    · exact (noAnnulus a).elim
  have injHeight (i : Fin H.surface.bands) : InjOn (H.surface.heightFunction (.inl i)) (Icc 0 1) := by
    intro u hu v hv eq
    by_contra ne
    wlog lt : u < v generalizing u v
    · exact this hv hu eq.symm (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne))
    obtain ⟨w,hw,crit⟩ := exists_deriv_eq_zero lt
      (H.surface.contDiff_projectedCore (.inl i)).continuous.snd.continuousOn eq
    let p : H.surface.CorePoint := ⟨.inl i,w,hu.1.trans hw.1.le,hw.2.le.trans hv.2⟩
    exact reg p ((H.surface.deriv_heightFunction p).symm.trans crit)
  have injective : Function.Injective H.surface.location := by
    rintro ⟨i|a,u⟩ ⟨j|b,v⟩ loc
    · change g i u.val = g j v.val at loc
      have idx : i = j := by
        by_contra ne
        have far := separation (e i) (e j) (e.injective.ne ne) u.val u.property v.val v.property
        have left := (close i u.val u.property).1
        have right := (close j v.val v.property).1
        rw [dist_comm] at left
        change dist (g j v.val) _ < ε at right
        rw [← loc] at right
        exact far.not_ge ((dist_triangle _ (g i u.val) _).trans
          (by linarith only [left,right]))
      subst j
      have par : u = v := Subtype.ext (injHeight i u.property v.property (congrArg Prod.snd loc))
      subst v
      rfl
    · exact (noAnnulus b).elim
    · exact (noAnnulus a).elim
    · exact (noAnnulus a).elim
  have noCross (p q : H.surface.CorePoint) (h : H.surface.Overcrossing p q) : False :=
    lt_irrefl _ ((injective h.1) ▸ h.2)
  have noEvent (a : Event H) : ¬ a.Occurs := by
    cases a with
    | coupon q => exact (noCoupon q).elim
    | crossing p q => exact noCross p q
    | minimum p | maximum p =>
      exact fun h ↦ reg p ((H.surface.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero)
  let F (q : Fin H.surface.coupons) : CouponFrame := (noCoupon q).elim
  obtain ⟨I,hi,E,d',_,cores,_,cover,_⟩ := exists_slicing_of_positive_core_framing F
    (fun q ↦ (noCoupon q).elim) (fun q ↦ (noCoupon q).elim)
    (fun q _ _ ↦ (noCoupon q).elim) (fun _ q ↦ (noCoupon q).elim) width
    (fun p zero ↦ reg p (congrArg Prod.snd zero)) (fun p q h ↦ (noCross p q h).elim)
    (fun p h ↦ (reg p h).elim) (fun a _ h ↦ (noEvent a h).elim)
  have gone (a : Event (H.moved I hi)) : ¬ a.Occurs := by
    obtain ⟨b,rfl⟩ := (Event.moveEquiv I hi).surjective a
    exact fun h ↦ noEvent b ((cover b).mp ((d'.complete _).mpr h))
  let : IsEmpty {a : Event G // a.Occurs} := ⟨fun a ↦ none a.val a.property⟩
  let : IsEmpty {a : Event (H.moved I hi) // a.Occurs} := ⟨fun a ↦ gone a.val a.property⟩
  refine ⟨I,hi,E,d',d'.readWord_eq_of_event_continuation d (Equiv.equivOfIsEmpty ..)
    (fun a ↦ isEmptyElim a) (fun A ↦ (gone A.feature.event A.feature.occurs).elim),cores⟩

end Turaev94.RibbonGraphs.StandardProjection
