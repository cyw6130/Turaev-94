/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.StrandFrames
public import Turaev94.RibbonGraphs.StandardPosition.WidthSupports
public import Turaev94.RibbonGraphs.StandardPosition.CouponContacts

/-!
# Relative ambient changes of core framings

A smooth one-parameter group of linear changes fixing each core tangent can
be realized by a common ambient isotopy. The construction fixes the centers
pointwise, both slab collars, and neighborhoods of all coupons. At a band
end the change is required to be stationary on a longitudinal neighborhood.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function
open scoped ContDiff Topology

/-- Simultaneously realize prescribed one-parameter groups of frame changes
by the actual spatial derivative of a boundary-fixing ambient isotopy. -/
theorem exists_ambient_core_frames {k l : ℕ} (G : RibbonSurface k l)
    (A : G.Strand → ℝ → ℝ → Space →L[ℝ] Space) (sm : ∀ i, ContDiff ℝ ∞ (uncurry (A i)))
    (start : ∀ i t, A i 0 t = ContinuousLinearMap.id ℝ Space)
    (add : ∀ i a b t, t ∈ Icc (0 : ℝ) 1 → (A i a t).comp (A i b t) = A i (a+b) t)
    (fixT : ∀ i a t, t ∈ Icc (0 : ℝ) 1 → A i a t (deriv (G.coreCurve i) t) = deriv (G.coreCurve i) t)
    (ends : ∀ b (e : Base), ∀ᶠ t in 𝓝 e.coordinate, ∀ a, A (.inl b) a t = ContinuousLinearMap.id ℝ Space)
    (per : ∀ j a, Periodic (A (.inr j) a) 1) :
    ∃ (I : AmbientIsotopy) (_ : I.FixesCollars),
      (∀ q x, x ∈ (G.coupon q).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → I.endpoint (G.coreCurve i t) = G.coreCurve i t ∧
        HasFDerivAt I.endpoint (A i 1 t) (G.coreCurve i t) := by
  classical
  let idL := ContinuousLinearMap.id ℝ Space
  let r (b : Fin G.bands) (t : ℝ) : ℝ := if ∀ a, A (.inl b) a t = idL then 1 else 0
  obtain ⟨β,cs,cp,sub,apart,one,ringOne⟩ := G.exists_width_plateaus r (fun b e ↦
    (ends b e).mono fun t ht ↦ by simp [r,idL,ht])
  let B i a t := A i a t - idL
  have kill i a t (ht : t ∈ Icc (0 : ℝ) 1) : B i a t (deriv (G.coreCurve i) t) = 0 := by
    simp [B,idL,fixT i a t ht]
  choose g gs val using fun i ↦ G.exists_strand_frame_displacement i (B i) ((sm i).sub contDiff_const)
    (kill i) (by rintro j rfl a t; simp [B,per j a t])
  let v (i : G.Strand) (a : ℝ) (x : Space) := β i x • (g i a x - g i 0 x)
  let f (a : ℝ) (x : Space) := x + ∑ i, v i a x
  have smooth : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add (ContDiff.sum fun i _ ↦
    ((cs i).comp contDiff_snd).smul ((gs i).sub ((gs i).comp (contDiff_const.prodMk contDiff_snd))))
  let K := ⋃ i, tsupport (β i)
  have compact : IsCompact K := isCompact_iUnion cp
  have inside (x : Space) (hx : x ∈ K) : x.2.2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (sub i x hi).1
  have off (a x) (hx : x ∉ K) : f a x = x := by
    have out (i) : x ∉ tsupport (β i) := fun h ↦ hx (mem_iUnion.mpr ⟨i,h⟩)
    simp [f,v,image_eq_zero_of_notMem_tsupport (out _)]
  have jet (i a t) (ht : t ∈ Icc (0 : ℝ) 1) : f a (G.coreCurve i t) = G.coreCurve i t ∧
      HasFDerivAt (f a) (A i a t) (G.coreCurve i t) := by
    let x := G.coreCurve i t
    have onP : x ∈ (G.strandPatch i).support := by
      cases i with
      | inl b => exact ⟨(1/2,t),⟨by norm_num,ht⟩,rfl⟩
      | inr j => exact ⟨(t,1/2),⟨ht,by norm_num⟩,rfl⟩
    have nb : ∀ᶠ y in 𝓝 x, ∀ j : G.Strand, j ≠ i → y ∉ tsupport (β j) := eventually_all.mpr fun j ↦ by
      by_cases eq : j = i
      · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
      · exact mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds
          (fun h ↦ disjoint_left.mp (apart j i eq) h onP)) fun y hy _ ↦ hy
    have germ : f a =ᶠ[𝓝 x] fun y ↦ y + v i a y := by
      filter_upwards [nb] with y hy
      apply congrArg (y + ·)
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ ne ↦ by
        simp [v,image_eq_zero_of_notMem_tsupport (hy j ne)]
    obtain ⟨z,d⟩ := val i a t ht
    obtain ⟨z₀,d₀⟩ := val i 0 t ht
    have fx : g i a x = 0 := z
    have fx₀ : g i 0 x = 0 := z₀
    have coeff : β i x • B i a t = B i a t := by
      cases i with
      | inl b =>
        by_cases active : ∀ a, A (.inl b) a t = idL
        · simp [B,active a]
        · rw [show β (.inl b) x = 1 from one b (1/2,t) ⟨by norm_num,ht⟩ (by simp [r,active]),one_smul]
      | inr j => rw [show β (.inr j) x = 1 from ringOne j (t,1/2) ⟨ht,by norm_num⟩,one_smul]
    have hd := (hasFDerivAt_id x).add (((cs i).differentiable (by decide) x).hasFDerivAt.smul (d.sub d₀))
    have zero : B i 0 t = 0 := by simp [B,start,idL]
    have sum : idL + B i a t = A i a t := add_sub_cancel _ _
    refine ⟨germ.self_of_nhds.trans (by simp [v,fx,fx₀]; rfl),?_⟩
    rw [zero,sub_zero,coeff,show (g i a - g i 0) x = 0 by simp [fx,fx₀],
      ContinuousLinearMap.smulRight_zero,add_zero,show ContinuousLinearMap.id ℝ Space + _ = _ from sum] at hd
    exact hd.congr_of_eventuallyEq germ
  have ev := AmbientIsotopy.eventually_exists_of_compact_family smooth compact inside off
    (show f 0 = id by funext x; simp [f,v])
  obtain ⟨n,⟨J,hJ,_⟩,hn⟩ := ((tendsto_one_div_atTop_nhds_zero_nat.eventually ev).and (eventually_gt_atTop 0)).exists
  let δ : ℝ := 1/n
  have total : (n : ℝ)*δ = 1 := by dsimp [δ]; field_simp [show (n : ℝ) ≠ 0 from by exact_mod_cast hn.ne']
  have iter (m : ℕ) : ∃ I : AmbientIsotopy, (∀ x ∉ K, I.endpoint x = x) ∧ ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      I.endpoint (G.coreCurve i t) = G.coreCurve i t ∧ HasFDerivAt I.endpoint (A i (m*δ) t) (G.coreCurve i t) := by
    induction m with
    | zero => exact ⟨.refl,fun _ _ ↦ rfl,fun i t _ ↦ ⟨rfl,by
        change HasFDerivAt id _ _
        simp only [Nat.cast_zero,zero_mul,start]
        exact hasFDerivAt_id _⟩⟩
    | succ m ih =>
      obtain ⟨I,fix,core⟩ := ih
      refine ⟨I.trans J,fun x hx ↦ (congrArg J.endpoint (fix x hx)).trans (hJ ▸ off _ _ hx),?_⟩
      intro i t ht
      obtain ⟨hx,dx⟩ := core i t ht
      obtain ⟨hh,dd⟩ := jet i δ t ht
      have dJ : HasFDerivAt J.endpoint (A i δ t) (I.endpoint (G.coreCurve i t)) := hJ.symm ▸ hx.symm ▸ dd
      have dc := dJ.comp _ dx
      rw [add i _ _ t ht,show δ+m*δ = (m+1 : ℕ)*δ by push_cast; ring] at dc
      exact ⟨(congrArg J.endpoint hx).trans (hJ ▸ hh),dc⟩
  obtain ⟨I,fix,core⟩ := iter n
  refine ⟨I,AmbientIsotopy.fixesCollars_of_eqOn_compl compact inside (fun x _ ↦ fix x),?_,fun i t ht ↦ total ▸ core i t ht⟩
  intro q x hx
  have out : x ∉ K := fun h ↦ (mem_iUnion.mp h).elim fun i hi ↦ (sub i x hi).2 q hx
  exact mem_of_superset (compact.isClosed.isOpen_compl.mem_nhds out) fun y hy ↦ fix y hy

end Turaev94.RibbonGraphs.RibbonSurface
