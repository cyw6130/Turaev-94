/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCoupons
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsProjection

/-!
# Disjoint frames for all marked coupons

The coupon centers can be moved to distinct nearby heights. Each marked rectangle is
straightened in its own chart and the isotopies compose because their supports are
disjoint. The height intervals of the resulting frames are pairwise disjoint.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

namespace FlatBox

/-- A coordinate coupon at any depth. -/
noncomputable def couponAt (B : FlatBox) (d : ℝ) : Coupon where
  param := fun p ↦ B.point p + (0,d,0)
  smooth := B.rectangle.smooth.add contDiff_const
  immersion p hp := by
    have hd : DifferentiableAt ℝ B.point p := B.rectangle.smooth.differentiable (by decide) p
    rw [(hd.hasFDerivAt.add_const (0,d,0)).fderiv]
    exact B.rectangle.immersion p hp
  embedding := fun _ hx _ hy eq ↦ B.rectangle.embedding hx hy (add_right_cancel eq)

theorem isBlackboard_couponAt (B : FlatBox) (d : ℝ) : (B.couponAt d).IsBlackboard := by
  intro p hp
  change 0 < pictureArea (picture (fderiv ℝ (fun u ↦ B.point u + (0,d,0)) p _))
    (picture (fderiv ℝ (fun u ↦ B.point u + (0,d,0)) p _))
  have hd : DifferentiableAt ℝ B.point p := B.rectangle.smooth.differentiable (by decide) p
  rw [(hd.hasFDerivAt.add_const (0,d,0)).fderiv]
  exact (SmoothPatch.isBlackboard_iff_positivelyOriented _).mpr B.positivelyOriented p hp

theorem realizes_couponAt (B : FlatBox) (d : ℝ) :
    ({ B.frame with depth := d } : CouponFrame).Realizes (B.couponAt d) := by
  let v : Space := (0,d,0)
  have tr (s : Set (ℝ × ℝ)) (x : Space) :
      x ∈ (fun u ↦ B.point u + v) '' s ↔ x-v ∈ B.point '' s := by
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,(add_sub_cancel_right ..).symm⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,(eq_sub_iff_add_eq.mp h)⟩
  constructor
  · ext x
    rw [show x ∈ (B.couponAt d).support ↔ x-v ∈ B.rectangle.support from tr unitSquare x,
      B.mem_support_iff]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    simp [v,picture,frame,sub_eq_zero,and_assoc,and_left_comm,and_comm]
  · intro b
    ext x
    have btr : x ∈ (B.couponAt d).base b ↔ x-v ∈ B.rectangle.base b := by
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u,hu,(add_sub_cancel_right ..).symm⟩
      · rintro ⟨u,hu,h⟩
        exact ⟨u,hu,eq_sub_iff_add_eq.mp h⟩
    rw [btr,B.mem_base_iff]
    cases b <;> simp [v,frame,baseHeight,CouponFrame.baseHeight,sub_eq_zero]

end FlatBox

private theorem exists_separate_centers {n : ℕ} (c : Fin n → Space) (U : Fin n → Set Space)
    (hu : ∀ i, IsOpen (U i)) (hc : ∀ i, c i ∈ U i) :
    ∃ v : Fin n → Space, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i + t • v i ∈ U i) ∧
      Injective (fun i ↦ (c i + v i).2.2) := by
  let shift (a : ℝ) (i : Fin n) : Space := (0,0,a*i.val)
  have near (i : Fin n) : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, c i + t • shift a i ∈ U i := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have cont : Continuous (fun p : ℝ × ℝ ↦ c i + p.2 • shift p.1 i) :=
      continuous_const.add (continuous_snd.smul (continuous_const.prodMk
        (continuous_const.prodMk (continuous_fst.mul continuous_const))))
    have eq : c i + t • shift 0 i = c i := by
      rw [show shift 0 i = 0 from Prod.ext rfl (Prod.ext rfl (zero_mul _)),smul_zero,add_zero]
    exact cont.continuousAt.preimage_mem_nhds ((hu i).mem_nhds ((congrArg (· ∈ U i) eq).mpr (hc i)))
  let bad (p : Fin n × Fin n) : ℝ := ((c p.2).2.2-(c p.1).2.2)/((p.1.val:ℝ)-p.2.val)
  have away : ∀ᶠ a in 𝓝[≠] (0 : ℝ), a ∉ range bad :=
    nhdsNE_le_cofinite _ (finite_range bad).compl_mem_cofinite
  obtain ⟨a,h,ha⟩ := (((eventually_all.mpr near).filter_mono nhdsWithin_le_nhds).and away).exists
  refine ⟨shift a,h,fun i j he ↦ ?_⟩
  by_contra ne
  have diff : (i.val : ℝ)-j.val ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ ne (Fin.ext (Nat.cast_injective (R := ℝ) h)))
  apply ha
  refine ⟨(i,j),(div_eq_iff diff).mpr ?_⟩
  change (c i).2.2+a*i.val = (c j).2.2+a*j.val at he
  linarith only [he]

private theorem exists_glued_isotopy {n : ℕ} (U : Fin n → Set Space) (disj : Pairwise (Disjoint on U))
    (inside : ∀ i, U i ⊆ slab) (I : Fin n → AmbientIsotopy)
    (fix : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, x ∉ U i → (I i).forward (t,x) = x) :
    ∃ J : AmbientIsotopy, (∀ i x, x ∈ U i → J.endpoint x = (I i).endpoint x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, (∀ i, x ∉ U i) → J.forward (t,x) = x := by
  classical
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have stays (i) (x) (hx : x ∈ U i) : (I i).endpoint x ∈ U i := by
    by_contra hn
    have h := (I i).maps_slab 1 ht (inside i hx)
    have eq := (I i).leftInvOn_endpoint.injOn (inside i hx) h (fix i 1 ht _ h hn).symm
    exact hn ((congrArg (· ∈ U i) eq).mp hx)
  have extend (S : Finset (Fin n)) : ∃ J : AmbientIsotopy,
      (∀ i ∈ S, ∀ x ∈ U i, J.endpoint x = (I i).endpoint x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, (∀ i ∈ S, x ∉ U i) → J.forward (t,x) = x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨.refl,by simp,fun _ _ _ _ _ ↦ rfl⟩
    | @insert j S hj ih =>
      obtain ⟨J,hJ,hfix⟩ := ih
      refine ⟨J.trans (I j), fun i hi x hx ↦ ?_, fun t ht x hx outside ↦ ?_⟩
      · change (I j).endpoint (J.endpoint x) = _
        obtain he | hi := Finset.mem_insert.mp hi
        · subst i
          exact congrArg (I j).endpoint (hfix 1 ht x (inside j hx) (fun i hi ↦
            disjoint_left.mp (disj (show j ≠ i from fun eq ↦ hj (eq ▸ hi))) hx))
        · rw [hJ i hi x hx]
          exact fix j 1 ht _ (inside i (stays i x hx)) (disjoint_left.mp
            (disj (show i ≠ j from fun eq ↦ hj (eq ▸ hi))) (stays i x hx))
      · change (I j).forward (t,J.forward (t,x)) = x
        rw [hfix t ht x hx (fun i hi ↦ outside i (Finset.mem_insert_of_mem hi)),
          fix j t ht x hx (outside j (Finset.mem_insert_self ..))]
  obtain ⟨J,hj,hfix⟩ := extend Finset.univ
  exact ⟨J,fun i ↦ hj i (Finset.mem_univ _),fun t ht x hx h ↦ hfix t ht x hx (fun i _ ↦ h i)⟩

/-- A single boundary-fixing ambient isotopy realizes marked flat blackboard coupons in
pairwise disjoint height intervals. The endpoint agrees with the new coupon chart at
every point of the closed square, including both ordered attachment bases. -/
theorem RibbonSurface.exists_flat_coupon_frames {k l : ℕ} (G : RibbonSurface k l) :
    ∃ (I : AmbientIsotopy) (Q : Fin G.coupons → Coupon) (F : Fin G.coupons → CouponFrame),
      (∀ i, (F i).Realizes (Q i) ∧ (Q i).IsBlackboard ∧
        ∀ p ∈ unitSquare, I.endpoint ((G.coupon i).param p) = (Q i).param p) ∧
      Pairwise (fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top)) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab,
        x.2.2 ≤ δ ∨ 1-δ ≤ x.2.2 → I.forward (t,x) = x := by
  classical
  let K := ⋃ i, (G.coupon i).support
  have compact : IsCompact K := isCompact_iUnion (fun i ↦ (G.coupon i).isCompact_support)
  have nearCollar : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x ∈ K, d < x.2.2 ∧ x.2.2 < 1-d := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hin := G.coupon_interior i hi
    exact ((isOpen_lt continuous_fst continuous_snd.snd.snd).inter (isOpen_lt
      continuous_snd.snd.snd (continuous_const.sub continuous_fst))).mem_nhds
        (show (0 : ℝ) < x.2.2 ∧ x.2.2 < 1-0 from ⟨hin.1,by simpa only [sub_zero] using hin.2⟩)
  obtain ⟨δ,⟨away,hδ⟩,half⟩ := (((nearCollar.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).and ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono
      nhdsWithin_le_nhds)).exists
  let W := {x : Space | x.2.2 ∈ Ioo δ (1-δ)}
  obtain ⟨e,he,hd⟩ := G.exists_disjoint_coupon_charts_within (W := W)
    (isOpen_Ioo.preimage continuous_snd.snd) (fun i x hx ↦ away x (mem_iUnion.mpr ⟨i,hx⟩))
  let U i := (e i).target
  let c i := (G.coupon i).param (1/2,1/2)
  have mem (i) {p} (hp : p ∈ unitSquare) : (G.coupon i).param p ∈ U i :=
    (he i).2.2.1 p ▸ (e i).map_source ((he i).1 ⟨rfl,hp⟩)
  obtain ⟨v,hv,inj⟩ := exists_separate_centers c U (fun i ↦ (e i).open_target)
    (fun i ↦ mem i (by norm_num [unitSquare]))
  let z i := (c i+v i).2.2
  let V i := ⋂ j : {j // j ≠ i}, {u : ℝ | dist u (z i) < dist u (z j.val)}
  have disjointV : Pairwise (Disjoint on V) := by
    intro i j h
    apply disjoint_left.mpr
    intro x hx hy
    exact lt_asymm (show dist x (z i) < dist x (z j) from
      mem_iInter.mp hx (⟨j,h.symm⟩ : {j // j ≠ i})) (mem_iInter.mp hy (⟨i,h⟩ : {i // i ≠ j}))
  have near (i) : (fun x : Space ↦ x.2.2) ⁻¹' V i ∈ 𝓝 (c i+v i) := by
    apply continuous_snd.snd.continuousAt.preimage_mem_nhds
    have ho : IsOpen (V i) := isOpen_iInter_of_finite (fun _ ↦
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
    apply ho.mem_nhds
    apply mem_iInter.mpr
    intro j
    change dist (z i) (z i) < dist (z i) (z j.val)
    rw [dist_self]
    exact dist_pos.mpr (inj.ne j.property.symm)
  choose I w h hw hh point small fix using fun i ↦ (G.coupon i).exists_flattening_isotopy
    (e i) (he i).1 (he i).2.2.2.1 (he i).2.2.2.2.1 (he i).2.1 (he i).2.2.1 (v i) (hv i) (near i)
  let B i : FlatBox := ⟨(c i+v i).1-w i/2,(c i+v i).1+w i/2,z i-h i/2,z i+h i/2,
    by linarith [hw i],by linarith [hh i]⟩
  let d i := (c i+v i).2.1
  have affine i p (hp : p ∈ unitSquare) :
      (I i).endpoint ((G.coupon i).param p) = ((B i).couponAt (d i)).param p := by
    rw [point i p hp]
    change _ = (B i).point (p.1,p.2) + (0,d i,0)
    rw [FlatBox.point_apply]
    ext <;> dsimp [B,z,d] <;> ring
  obtain ⟨J,hJ,hfix⟩ := exists_glued_isotopy U hd (fun i x hx ↦
    ⟨((he i).2.1 x hx).1.le,((he i).2.1 x hx).2.le⟩) I fix
  refine ⟨J,fun i ↦ (B i).couponAt (d i),fun i ↦ { (B i).frame with depth := d i },
    fun i ↦ ⟨(B i).realizes_couponAt _,(B i).isBlackboard_couponAt _,
      fun p hp ↦ (hJ _ _ (mem i hp)).trans (affine i p hp)⟩,?_,δ,hδ,half,?_⟩
  have heights (i) : Icc (B i).bottom (B i).top ⊆ V i := by
    intro y hy
    let x : Space := ((B i).left,d i,y)
    have hm : x ∈ ((B i).couponAt (d i)).support :=
      ((B i).realizes_couponAt (d i)).1 ▸ ⟨⟨⟨le_rfl,(B i).width_pos.le⟩,hy⟩,rfl⟩
    obtain ⟨p,hp,eq⟩ := hm
    have img := small i (mem_image_of_mem _ (mem_image_of_mem (G.coupon i).param hp))
    rwa [affine i p hp,eq] at img
  exact fun i j hij ↦ (disjointV hij).mono (heights i) (heights j)
  intro t ht x hx collar
  apply hfix t ht x hx
  intro i hi
  have hz := (he i).2.2.2.2.2 hi
  exact collar.elim hz.1.not_ge hz.2.not_ge

end Turaev94.RibbonGraphs
