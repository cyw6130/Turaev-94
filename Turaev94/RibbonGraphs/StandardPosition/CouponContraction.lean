/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CouponCutoffs
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsIsotopy

/-!
# Simultaneous contractions in the coupon columns

A compactly supported ambient motion contracts each picture rectangle towards
a chosen point by a factor depending on depth and position. It leaves depth
unchanged. On the region where a cutoff is one, iteration acts by powers of
a single positive homothety.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

namespace CouponFrame

private theorem homothety_mem {F : CouponFrame} {c u : ℝ × ℝ}
    (hc : c ∈ F.rectangle) (hu : u ∈ F.rectangle) {r : ℝ} (hr : r ∈ Icc 0 1) :
    c + r • (u-c) ∈ F.rectangle := by
  have eq : c + r • (u-c) = (1-r) • c + r • u := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  exact eq ▸ ((convex_Icc _ _).prod (convex_Icc _ _)) hc hu
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

/-- One ambient step simultaneously contracts every marked rectangle on each
depth slice. Cutoffs for the other rectangles vanish throughout that column. -/
private theorem exists_contraction_step {n : ℕ} (F : Fin n → CouponFrame)
    (c : Fin n → ℝ × ℝ) (b : Fin n → Space → ℝ) (sm : ∀ i, ContDiff ℝ ∞ (b i))
    (compact : ∀ i, HasCompactSupport (b i))
    (supp : ∀ i x, x ∈ tsupport (b i) → x.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ j, j ≠ i → x.2.2 ∉ Icc (F j).bottom (F j).top) :
    ∃ (I : AmbientIsotopy) (a : ℝ), a ∈ Ioo 0 1 ∧
      (∀ x, (I.endpoint x).2.1 = x.2.1) ∧
      (∀ x, (∀ i, x ∉ tsupport (b i)) → I.endpoint x = x) ∧
      ∀ q x, picture x ∈ (F q).rectangle →
        picture (I.endpoint x) = c q + (1-a*b q x) • (picture x-c q) := by
  classical
  let V (x : Space) : ℝ × ℝ := ∑ i, b i x • (c i - picture x)
  let f (a : ℝ) (x : Space) : Space := (x.1 + a*(V x).1,x.2.1,x.2.2 + a*(V x).2)
  have pic : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  have sV : ContDiff ℝ ∞ V := ContDiff.sum fun i _ ↦ (sm i).smul (contDiff_const.sub pic)
  have sf : ContDiff ℝ ∞ (uncurry f) := by
    have v := sV.comp (contDiff_snd (E := ℝ))
    exact (contDiff_snd.fst.add (contDiff_fst.mul v.fst)).prodMk
      (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.add (contDiff_fst.mul v.snd)))
  let K := ⋃ i, tsupport (b i)
  have off {x : Space} (h : x ∉ K) : V x = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun hi ↦ h (mem_iUnion.mpr ⟨i,hi⟩)),zero_smul]
  have fix (a x) (hx : x ∉ K) : f a x = x := by simp [f,off hx]
  have ev := AmbientIsotopy.eventually_exists_of_compact_family sf (isCompact_iUnion compact)
    (fun x hx ↦ by obtain ⟨i,h⟩ := mem_iUnion.mp hx; exact (supp i x h).1) fix
    (show f 0 = id by funext x; simp [f])
  obtain ⟨a,⟨⟨I,hI,_⟩,ha⟩,ha'⟩ := (((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).and ((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨I,a,⟨ha,ha'⟩,fun x ↦ hI ▸ rfl,fun x hx ↦ hI ▸ fix a x (fun h ↦ (mem_iUnion.mp h).elim fun i hi ↦ hx i hi),?_⟩
  intro q x hx
  have Vq : V x = b q x • (c q - picture x) := by
    apply Finset.sum_eq_single_of_mem q (Finset.mem_univ _)
    intro i _ ne
    rw [image_eq_zero_of_notMem_tsupport (fun hi ↦ (supp i x hi).2 q ne.symm hx.2),zero_smul]
  rw [hI]
  ext <;> simp only [f,picture,Vq,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring

/-- There is one iterate for which the entire rectangle is sent into a
prescribed neighborhood of its center on every depth slice marked for full
contraction. At other depths every iterate still preserves the rectangle. -/
theorem exists_column_contraction {n : ℕ} (F : Fin n → CouponFrame)
    (c : Fin n → ℝ × ℝ) (hc : ∀ i, c i ∈ (F i).rectangle)
    (U : Fin n → Set (ℝ × ℝ)) (hU : ∀ i, U i ∈ 𝓝 (c i))
    (D : Fin n → Set ℝ) (b : Fin n → Space → ℝ) (sm : ∀ i, ContDiff ℝ ∞ (b i))
    (bd : ∀ i x, b i x ∈ Icc 0 1) (compact : ∀ i, HasCompactSupport (b i))
    (supp : ∀ i x, x ∈ tsupport (b i) → x.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ j, j ≠ i → x.2.2 ∉ Icc (F j).bottom (F j).top)
    (one : ∀ i x, picture x ∈ (F i).rectangle → x.2.1 ∈ D i → b i x = 1) :
    ∃ J : AmbientIsotopy, (∀ x, (J.endpoint x).2.1 = x.2.1) ∧
      (∀ x, (∀ i, x ∉ tsupport (b i)) → J.endpoint x = x) ∧
      ∀ i x, picture x ∈ (F i).rectangle → picture (J.endpoint x) ∈ (F i).rectangle ∧
        (x.2.1 ∈ D i → picture (J.endpoint x) ∈ U i) := by
  obtain ⟨I,a,ha,depth,fix,step⟩ := exists_contraction_step F c b sm compact supp
  have iter (m : ℕ) : ∃ J : AmbientIsotopy, (∀ x, (J.endpoint x).2.1 = x.2.1) ∧
      (∀ x, (∀ i, x ∉ tsupport (b i)) → J.endpoint x = x) ∧
      ∀ i x, picture x ∈ (F i).rectangle → picture (J.endpoint x) ∈ (F i).rectangle ∧
        (x.2.1 ∈ D i → picture (J.endpoint x) = c i + (1-a)^m • (picture x-c i)) := by
    induction m with
    | zero => exact ⟨.refl,fun _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ hx ↦ ⟨hx,fun _ ↦ by simp [AmbientIsotopy.endpoint, AmbientIsotopy.refl]⟩⟩
    | succ m ih =>
      obtain ⟨J,dJ,fJ,sJ⟩ := ih
      refine ⟨J.trans I,fun x ↦ (depth _).trans (dJ x),?_,?_⟩
      · intro x hx
        change I.endpoint (J.endpoint x) = x
        rw [fJ x hx,fix x hx]
      · intro i x hx
        obtain ⟨mem,exactJ⟩ := sJ i x hx
        change picture (I.endpoint (J.endpoint x)) ∈ _ ∧ _
        rw [step i _ mem]
        have hb := bd i (J.endpoint x)
        have hr : 1-a*b i (J.endpoint x) ∈ Icc 0 1 :=
          ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hb.2 ha.1.le).trans (by simpa using ha.2.le)),
            sub_le_self _ (mul_nonneg ha.1.le hb.1)⟩
        refine ⟨homothety_mem (hc i) mem hr,fun hd ↦ ?_⟩
        change picture (I.endpoint (J.endpoint x)) = _
        rw [step i _ mem,one i _ mem ((dJ x).symm ▸ hd),mul_one,exactJ hd,add_sub_cancel_left,
          smul_smul,pow_succ']
  have near (i) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u ∈ (F i).rectangle, c i + r • (u-c i) ∈ U i := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro u _
    have cont : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ c i + p.1 • (p.2-c i)) :=
      continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))
    apply cont.continuousAt.preimage_mem_nhds
    simpa using hU i
  have lim : Tendsto (fun m : ℕ ↦ (1-a)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ha.2.le) (sub_lt_self 1 ha.1)
  obtain ⟨m,hm⟩ := (eventually_all.mpr fun i ↦ lim.eventually (near i)).exists
  obtain ⟨J,dJ,fJ,sJ⟩ := iter m
  exact ⟨J,dJ,fJ,fun i x hx ↦ ⟨(sJ i x hx).1, fun hd ↦ (sJ i x hx).2 hd ▸ hm i _ hx⟩⟩

end CouponFrame

end Turaev94.RibbonGraphs
