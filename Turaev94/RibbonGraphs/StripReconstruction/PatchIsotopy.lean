/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Relative isotopies from small supported chart motions

A sufficiently small displacement has a smooth ambient inverse. For a semigroup
of chart motions, iterating a single small step realizes the full contraction.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.WidthContraction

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



private theorem mapsTo_slab_of_fixes_planes {f : Space → Space} (cf : Continuous f)
    (inj : Injective f) (fix : ∀ p : Space, p.2.2 = 0 ∨ p.2.2 = 1 → f p = p) :
    MapsTo f slab slab := by
  rintro ⟨x,y,z⟩ hz
  let h (t : ℝ) := (f (x,y,t)).2.2
  have cont : Continuous h := cf.snd.snd.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id))
  have zero : h 0 = 0 := congrArg (fun p : Space ↦ p.2.2) (fix (x,y,0) (.inl rfl))
  have one : h 1 = 1 := congrArg (fun p : Space ↦ p.2.2) (fix (x,y,1) (.inr rfl))
  have pre {a t : ℝ} (ha : a = 0 ∨ a = 1) (eq : h t = a) : t = a := by
    let p := f (x,y,t)
    have e : (x,y,t) = p := inj (fix p (ha.imp (eq.trans ·) (eq.trans ·))).symm
    exact (congrArg (fun q : Space ↦ q.2.2) e).trans eq
  change h z ∈ Icc 0 1
  constructor
  · by_contra! neg
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hz.2 cont.continuousOn
      (show 0 ∈ Icc (h z) (h 1) from ⟨neg.le,zero_le_one.trans_eq one.symm⟩)
    have eq := pre (.inl rfl) he
    have zz := le_antisymm (ht.1.trans eq.le) hz.1
    exact neg.ne (zz ▸ zero)
  · by_contra! gt
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hz.1 cont.continuousOn
      (show 1 ∈ Icc (h 0) (h z) from ⟨zero.le.trans zero_le_one,gt.le⟩)
    have eq := pre (.inr rfl) he
    have zz := le_antisymm hz.2 (eq.ge.trans ht.2)
    exact gt.ne' (zz ▸ one)

/-- Realize a sufficiently small member of a smooth family fixing the boundary planes.
The isotopy fixes the complement of the common compact support throughout. -/
theorem eventually_exists_of_compact_family {F : ℝ → Space → Space}
    (hs : ContDiff ℝ ∞ (uncurry F)) {K : Set Space} (hk : IsCompact K)
    (hplanes : ∀ a (p : Space), p.2.2 = 0 ∨ p.2.2 = 1 → F a p = p) (hfix : ∀ a x, x ∉ K → F a x = x)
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
  have slice_inj (t : ℝ) : Injective (F (a * χ t)) := by
    intro x y eq
    exact congrArg Prod.snd (e.injective (show e (t,x) = e (t,y) by rw [he]; exact Prod.ext rfl eq))
  have back_fix (t : ℝ) (p : Space) (hp : p.2.2 = 0 ∨ p.2.2 = 1) :
      (e.symm (t,p)).2 = p := slice_inj t ((inverse t p).trans (hplanes _ p hp).symm)
  let I : AmbientIsotopy :=
    { forward := fun p ↦ (T a p).2
      backward := fun p ↦ (e.symm p).2
      smooth := (hT.comp (contDiff_const.prodMk contDiff_id)).snd
      smooth_inv := inv.snd
      maps_slab := fun t _ ↦ mapsTo_slab_of_fixes_planes
        (f := F (a * χ t)) (hs.comp (contDiff_const.prodMk contDiff_id)).continuous (slice_inj t) (hplanes _)
      inv_maps_slab := fun t _ ↦ mapsTo_slab_of_fixes_planes
        (inv.continuous.snd.comp (continuous_const.prodMk continuous_id))
        (fun x y eq ↦ (inverse t x).symm.trans ((congrArg _ eq).trans (inverse t y))) (back_fix t)
      left_inv := fun t _ x _ ↦ congrArg Prod.snd (left t x)
      right_inv := fun t _ x _ ↦ inverse t x
      start := fun x _ ↦ by simp [T,χ,h₀]
      fixed := fun _ _ x hx ↦ hplanes _ x hx }
  refine ⟨I,?_,fun t x hx ↦ congrArg Prod.snd (tf a t x hx)⟩
  funext x
  change F (a * (1 * b 1)) x = _
  rw [one,one_mul,mul_one]

/-- Realize finitely many supported chart motions in the open slab at once.
The endpoint fixes the complement of the union of their compact supports. -/
theorem exists_isotopy_of_patch_semigroups {ι : Type*} [Fintype ι]
    (P : ι → SmoothPatch) (φ : ι → ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (pres : ∀ i a, 0 ≤ a → MapsTo (φ i a) unitSquare unitSquare)
    (start : ∀ i p, φ i 0 p = p)
    (add : ∀ i a b p, φ i a (φ i b p) = φ i (a+b) p)
    (v : ι → ℝ → Space → Space) (smooth : ∀ i, ContDiff ℝ ∞ (uncurry (v i)))
    (K : ι → Set Space) (compact : ∀ i, IsCompact (K i))
    (inside : ∀ i x, x ∈ K i → x.2.2 ∈ Ioo (0 : ℝ) 1)
    (off : ∀ i a x, x ∉ K i → v i a x = 0)
    (disj : ∀ i j, i ≠ j → Disjoint (K i) (P j).support)
    (own : ∀ i a, a ∈ Icc (0 : ℝ) 1 → ∀ p ∈ unitSquare,
      v i a ((P i).param p) = (P i).param (φ i a p) - (P i).param p) :
    ∃ I : AmbientIsotopy, (∀ x, (∀ i, x ∉ K i) → I.endpoint x = x) ∧
      ∀ i p, p ∈ unitSquare → I.endpoint ((P i).param p) = (P i).param (φ i 1 p) := by
  classical
  let f (a : ℝ) (x : Space) := x + ∑ i, (v i a x - v i 0 x)
  have sm : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add (ContDiff.sum fun i _ ↦
    (smooth i).sub ((smooth i).comp (contDiff_const.prodMk contDiff_snd)))
  have outside (a x) (hx : x ∉ ⋃ i, K i) : f a x = x := by
    have h i : x ∉ K i := fun hi ↦ hx (mem_iUnion.mpr ⟨i,hi⟩)
    simp [f,off _ _ _ (h _)]
  have patch (i a) (ha : a ∈ Icc (0 : ℝ) 1) (p) (hp : p ∈ unitSquare) :
      f a ((P i).param p) = (P i).param (φ i a p) := by
    let x := (P i).param p
    have sum : ∑ j, (v j a x - v j 0 x) = v i a x - v i 0 x := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro j _ ne
      have out : x ∉ K j := fun hj ↦ disjoint_left.mp (disj j i ne) hj ⟨p,hp,rfl⟩
      rw [off j a x out,off j 0 x out,sub_self]
    change x + _ = _
    rw [sum,own i a ha p hp,own i 0 ⟨le_rfl,zero_le_one⟩ p hp,start,sub_self,sub_zero]
    abel
  have ev := eventually_exists_of_compact_family sm (isCompact_iUnion compact)
    (fun a x hx ↦ outside a x (by
      intro mem
      obtain ⟨i,hm⟩ := mem_iUnion.mp mem
      exact hx.elim (inside i x hm).1.ne' (inside i x hm).2.ne)) outside
    (show f 0 = id by funext x; simp [f])
  obtain ⟨n,⟨I,hI,_⟩,hn⟩ := ((tendsto_one_div_atTop_nhds_zero_nat.eventually ev).and
    (eventually_gt_atTop 0)).exists
  let δ : ℝ := 1 / n
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have bd : δ ∈ Icc (0 : ℝ) 1 := ⟨(one_div_pos.mpr pos).le,by simpa only [δ,one_div] using inv_le_one_of_one_le₀ le⟩
  have iter (m : ℕ) : ∃ J : AmbientIsotopy, (∀ x, (∀ i, x ∉ K i) → J.endpoint x = x) ∧
      ∀ i p, p ∈ unitSquare → J.endpoint ((P i).param p) = (P i).param (φ i (m*δ) p) := by
    induction m with
    | zero =>
      exact ⟨.refl,fun _ _ ↦ rfl,fun i p _ ↦ by simp [AmbientIsotopy.refl,AmbientIsotopy.endpoint,start]⟩
    | succ m ih =>
      obtain ⟨J,fix,onP⟩ := ih
      refine ⟨J.trans I,?_,?_⟩
      · intro x hx
        change I.endpoint (J.endpoint x) = x
        rw [fix x hx,hI]
        exact outside _ _ (fun h ↦ (mem_iUnion.mp h).elim fun i hi ↦ hx i hi)
      · intro i p hp
        change I.endpoint (J.endpoint ((P i).param p)) = _
        rw [onP i p hp,hI,patch i δ bd _ (pres i _ (mul_nonneg (Nat.cast_nonneg _) bd.1) hp),add]
        congr 2
        push_cast
        ring
  obtain ⟨J,fix,onP⟩ := iter n
  have eq : (n : ℝ)*δ = 1 := by dsimp [δ]; field_simp
  exact ⟨J,fix,fun i p hp ↦ eq ▸ onP i p hp⟩

end Turaev94.RibbonGraphs.WidthContraction
