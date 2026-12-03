/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsCharts
public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending local deformations of coupon charts

A smooth family through the identity, supported on a fixed compact subset of the
open slab, gives a boundary-fixing ambient isotopy for every sufficiently small
parameter. Uniform control of the derivative is taken on the space-time track, so
the inverse is jointly smooth in space and time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology NNReal

private theorem eventually_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {F : ℝ → E → E} (hs : ContDiff ℝ ∞ (uncurry F))
    {K : Set E} (hk : IsCompact K) (hfix : ∀ a x, x ∉ K → F a x = x) (h₀ : F 0 = id) :
    ∀ᶠ a in 𝓝 0, ∃ e : E ≃ₜ E, (e : E → E) = F a ∧ ContDiff ℝ ∞ e.symm := by
  let I := ContinuousLinearMap.id ℝ E
  let S := {L : E →L[ℝ] E | ‖L - I‖ < 1/2 ∧ L.IsInvertible}
  have hnorm : Continuous (fun L : E →L[ℝ] E ↦ ‖L - I‖) := (continuous_id.sub continuous_const).norm
  have op : IsOpen S := (isOpen_lt hnorm (continuous_const (y := (1/2 : ℝ)))).inter
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hi : I ∈ S := ⟨by simp, ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩⟩
  have df : Continuous (fun p : ℝ × E ↦ fderiv ℝ (F p.1) p.2) := by
    have h : ContDiff ℝ ∞ (uncurry (fun z : ℝ × E ↦ F z.1)) :=
      hs.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (h.fderiv (n := 0) contDiff_snd (by decide)).continuous
  have ev := hk.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun a x ↦ fderiv ℝ (F a) x ∈ S) (fun x _ ↦ df.continuousAt.eventually
      (op.mem_nhds (show fderiv ℝ (F 0) x ∈ S by rw [h₀, fderiv_id]; exact hi)))
  filter_upwards [ev] with a ha
  have hd (x : E) : fderiv ℝ (F a) x ∈ S := by
    by_cases hx : x ∈ K
    · exact ha x hx
    · have eq : F a =ᶠ[𝓝 x] id :=
        Filter.mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds hx) (fun y hy ↦ hfix a y hy)
      rw [eq.fderiv_eq, fderiv_id]
      exact hi
  have sm : ContDiff ℝ ∞ (F a) := hs.comp (contDiff_const.prodMk contDiff_id)
  have d := sm.differentiable (by decide)
  have lip : LipschitzWith (1/2 : ℝ≥0) (F a - id) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (d.sub differentiable_id)
    intro x
    rw [fderiv_sub (d x) differentiableAt_id, fderiv_id]
    exact_mod_cast (hd x).1.le
  have approx : ApproximatesLinearOn (F a) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ (1/2) :=
    LipschitzOnWith.approximatesLinearOn (f' := (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E))
      lip.lipschitzOnWith
  have small : (1/2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    simp
    norm_num
  let e := approx.toHomeomorph (F a) (Or.inr small)
  refine ⟨e,rfl,contDiff_iff_contDiffAt.mpr fun y ↦ ?_⟩
  obtain ⟨L,hL⟩ := (hd (e.symm y)).2
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (Set.mem_univ _)
    (hL.symm ▸ (d _).hasFDerivAt) sm.contDiffAt

namespace AmbientIsotopy

/-- Realize a sufficiently small member of a compactly supported smooth family, relative
to the complement of its support throughout the isotopy. -/
theorem eventually_exists_of_compact_family {F : ℝ → Space → Space}
    (hs : ContDiff ℝ ∞ (uncurry F)) {K : Set Space} (hk : IsCompact K)
    (hslab : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) (hfix : ∀ a x, x ∉ K → F a x = x)
    (h₀ : F 0 = id) :
    ∀ᶠ a in 𝓝 0, ∃ I : AmbientIsotopy, I.endpoint = F a ∧
      ∀ t x, x ∉ K → I.forward (t,x) = x := by
  obtain ⟨b, _, hb, smooth, _, one⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (x := (1 : ℝ)) (univ_mem : (univ : Set ℝ) ∈ 𝓝 1)
  let χ t := t * b t
  have hχ : ContDiff ℝ ∞ χ := contDiff_id.mul smooth
  let T (a : ℝ) (p : ℝ × Space) := (p.1, F (a * χ p.1) p.2)
  have hT : ContDiff ℝ ∞ (uncurry T) :=
    contDiff_snd.fst.prodMk (hs.comp
      ((contDiff_fst.mul (hχ.comp contDiff_snd.fst)).prodMk contDiff_snd.snd))
  have tf (a t) (x : Space) (h : x ∉ K) : T a (t,x) = (t,x) :=
    Prod.ext rfl (hfix _ _ h)
  have fixed (a : ℝ) (p : ℝ × Space) (h : p ∉ tsupport b ×ˢ K) : T a p = p := by
    by_cases hx : p.2 ∈ K
    · have ht : p.1 ∉ tsupport b := fun hh ↦ h ⟨hh,hx⟩
      simp [T, χ, image_eq_zero_of_notMem_tsupport ht, h₀]
    · exact tf a p.1 p.2 hx
  have zero : T 0 = id := by funext p; simp [T,h₀]
  filter_upwards [eventually_homeomorph hT (hb.prod hk) fixed zero] with a ha
  obtain ⟨e,he,inv⟩ := ha
  have left (t : ℝ) (x : Space) : e.symm (T a (t,x)) = (t,x) := he ▸ e.symm_apply_apply _
  have right (p : ℝ × Space) : T a (e.symm p) = p := he ▸ e.apply_symm_apply _
  have time (p : ℝ × Space) : (e.symm p).1 = p.1 := by
    simpa only [T] using congrArg Prod.fst (right p)
  have inverse (t : ℝ) (x : Space) : F (a * χ t) (e.symm (t,x)).2 = x := by
    have h := congrArg Prod.snd (right (t,x))
    change F (a * χ (e.symm (t,x)).1) _ = x at h
    rwa [time] at h
  have outer (x : Space) (h : x ∉ slab) : x ∉ K :=
    fun hx ↦ h ⟨(hslab _ hx).1.le,(hslab _ hx).2.le⟩
  let I : AmbientIsotopy :=
    { forward := fun p ↦ (T a p).2
      backward := fun p ↦ (e.symm p).2
      smooth := (hT.comp (contDiff_const.prodMk contDiff_id)).snd
      smooth_inv := inv.snd
      maps_slab := fun t _ x hx ↦ by
        by_contra hn
        have hf := tf a t (T a (t,x)).2 (outer _ hn)
        have eq := e.injective (show e (t,x) = e (t,(T a (t,x)).2) by rw [he]; exact hf.symm)
        have point : x = (T a (t,x)).2 := congrArg Prod.snd eq
        exact hn ((congrArg (· ∈ slab) point).mp hx)
      inv_maps_slab := fun t _ x hx ↦ by
        by_contra hn
        have eq := (hfix (a * χ t) _ (outer _ hn)).symm.trans (inverse t x)
        exact hn (eq.symm ▸ hx)
      left_inv := fun t _ x _ ↦ congrArg Prod.snd (left t x)
      right_inv := fun t _ x _ ↦ inverse t x
      start := fun x _ ↦ by simp [T,χ,h₀]
      fixed := fun t _ x hx ↦ congrArg Prod.snd (tf a t x (by
        intro h
        exact hx.elim (hslab _ h).1.ne' (hslab _ h).2.ne)) }
  refine ⟨I,?_,fun t x hx ↦ congrArg Prod.snd (tf a t x hx)⟩
  funext x
  change F (a * (1 * b 1)) x = _
  rw [one,one_mul,mul_one]

end AmbientIsotopy

end Turaev94.RibbonGraphs
