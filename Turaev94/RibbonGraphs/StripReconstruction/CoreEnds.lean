/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainBand
import Turaev94.RibbonGraphs.CategoryProofs.ChainFiber
import Turaev94.RibbonGraphs.CategoryProofs.ChainStraightening
import Turaev94.RibbonGraphs.StripReconstruction.HeightMarkers
import Turaev94.RibbonGraphs.RealizationProofs.SlicedAffineHeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# Choosing the endpoints of a comparison core

A relative ambient isotopy fixes each point of a free boundary interval.
An edge-preserving change of band coordinates can put the endpoints of its
middle trace at prescribed interior parameters. The chart agrees with the
original one outside arbitrarily short neighborhoods of the two ends.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Band

open Set Function HeightShift
open scoped ContDiff

private theorem exists_width_change {a δ : ℝ} (ha : a ∈ Ioo 0 1) (hδ : 0 < δ) :
    ∃ g : IntervalReparam, g.toFun (0,1/2) = a ∧ ∀ t x, δ ≤ t → g.toFun (t,x) = x := by
  have mid : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨A,hA,fA⟩ := exists_deformation_at_height le_rfl le_rfl mid ha
  let blend (k : ℝ → ℝ) (w s : ℝ) := (1-w)*s + w*k s
  have speed (k : ℝ → ℝ) (sk : ContDiff ℝ ∞ k) (pk : ∀ x, 0 < deriv k x)
      (w : ℝ) (hw : w ∈ Icc 0 1) (x : ℝ) : 0 < deriv (blend k w) x := by
    have hd := ((hasDerivAt_id x).const_mul (1-w)).add (((sk.differentiable (by decide) x).hasDerivAt).const_mul w)
    rw [show deriv (blend k w) x = _ from hd.deriv,mul_one]
    rcases hw.1.eq_or_lt with eq | lt
    · rw [← eq,sub_zero,zero_mul,add_zero]
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw.2) (mul_pos lt (pk x))
  have make (K : Deformation) (bound : ∀ x, x ≤ 0 ∨ 1 ≤ x → K.heightMap x = x)
      (w : ℝ → ℝ) (sw : ContDiff ℝ ∞ w) (hw : ∀ t, w t ∈ Icc 0 1) :
      ∃ g : IntervalReparam, ∀ t x, g.toFun (t,x) = blend K.heightMap (w t) x := by
    let f (p : ℝ × ℝ) := blend K.heightMap (w p.1) p.2
    have sm : ContDiff ℝ ∞ f := ((contDiff_const.sub (sw.comp contDiff_fst)).mul contDiff_snd).add
      ((sw.comp contDiff_fst).mul (K.smooth_heightMap.comp contDiff_snd))
    have low (t) : f (t,0) = 0 := by simp only [f,blend,bound 0 (.inl le_rfl),mul_zero,add_zero]
    have high (t) : f (t,1) = 1 := by dsimp only [f,blend]; rw [bound 1 (.inr le_rfl)]; ring
    refine ⟨{ toFun := f, smooth := sm, positive := fun t _ x _ ↦ speed _ K.smooth_heightMap K.speed _ (hw t) x
              bijective := fun t _ ↦ ?_ },fun _ _ ↦ rfl⟩
    have inc := strictMono_of_deriv_pos (speed _ K.smooth_heightMap K.speed _ (hw t))
    have cont : Continuous (fun x ↦ f (t,x)) := sm.continuous.comp (continuous_const.prodMk continuous_id)
    have eq := cont.image_Icc_of_strictMono (a := 0) (b := 1) inc
    change _ = Icc (f (t,0)) (f (t,1)) at eq
    rw [low,high] at eq
    exact ⟨fun x hx ↦ eq ▸ mem_image_of_mem _ hx,inc.injective.injOn,eq.ge⟩
  let l (t : ℝ) := 1-rise 0 δ t
  have rise_mem (a b t : ℝ) : rise a b t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  obtain ⟨g,ag⟩ := make A fA l (contDiff_const.sub (smooth_rise ..)) (fun t ↦
    ⟨sub_nonneg.mpr (rise_mem 0 δ t).2,sub_le_self _ (rise_mem 0 δ t).1⟩)
  refine ⟨g,?_,fun t x ht ↦ ?_⟩
  · rw [ag]
    simp only [l,rise_zero hδ le_rfl,blend,sub_zero,sub_self,zero_mul,one_mul,zero_add,hA]
  · rw [ag]
    simp only [l,rise_one hδ ht,blend,sub_self,sub_zero,one_mul,zero_mul,add_zero]

/-- Choose the core endpoint on each of the two bases of a band. The two
transverse reparametrizations taper to the identity in the specified margins. -/
theorem exists_reparam_core_ends (B : Band) {a b δ : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hδ : 0 < δ) (hgap : δ < 1/2) :
    ∃ φ : BandReparam, (B.reparam φ).param (1/2,0) = B.param (a,0) ∧
      (B.reparam φ).param (1/2,1) = B.param (b,1) ∧
      ∀ p : ℝ × ℝ, p.2 ∈ Icc δ (1-δ) → φ.toFun p = p := by
  obtain ⟨g,hg,off⟩ := exists_width_change ha hδ
  obtain ⟨k,hk,away⟩ := exists_width_change hb hδ
  let φ := g.transverseEdges.trans (k.indexedFromBase .top).transverseEdges
  have applyφ (u t : ℝ) : φ.toFun (u,t) = (k.toFun (1-t,g.toFun (t,u)),t) := by
    simp only [φ,BandReparam.trans,IntervalReparam.transverseEdges,IntervalReparam.transverse,
      IntervalReparam.indexedFromBase,Base.atDistance,Base.coordinate,Base.inwardSign,comp_apply,mul_neg_one,sub_eq_add_neg]
  have far : δ ≤ 1 := by linarith only [hgap]
  refine ⟨φ,congrArg B.param ?_,congrArg B.param ?_,fun ⟨u,t⟩ ht ↦ ?_⟩
  · rw [applyφ,sub_zero,away _ _ far,hg]
  · rw [applyφ,sub_self,off _ _ far,hk]
  · rw [applyφ,off _ _ ht.1,away _ _ (by linarith only [ht.2])]

private theorem base_chart (B : Band) (e : Base) :
    ∃ h : unitInterval ≃ₜ B.base e, ∀ u, (h u).val = B.param (u.val,e.coordinate) := by
  let f (u : unitInterval) : B.base e := ⟨B.param (u.val,e.coordinate),u.val,u.property,rfl⟩
  have bij : Bijective f := by
    constructor
    · intro u v eq
      have c : e.coordinate ∈ Icc (0:ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
      exact Subtype.ext (congrArg Prod.fst (B.embedding ⟨u.property,c⟩ ⟨v.property,c⟩
        (congrArg Subtype.val eq)))
    · rintro ⟨x,u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  have cont : Continuous f := (B.smooth.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cont,fun _ ↦ rfl⟩

private theorem exists_width_of_base_eq (A B : Band) (e f : Base) (same : A.base e = B.base f) :
    ∃ w ∈ Ioo (0:ℝ) 1, B.param (w,f.coordinate) = A.param (1/2,e.coordinate) := by
  obtain ⟨g,hg⟩ := base_chart A e
  obtain ⟨h,hh⟩ := base_chart B f
  let k := g.trans ((Homeomorph.setCongr same).trans h.symm)
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have low : (0 : unitInterval) < m := by change 0 < (1/2 : ℝ); norm_num
  have high : m < (1 : unitInterval) := by change (1/2 : ℝ) < 1; norm_num
  have inside : (k m).val ∈ Ioo (0:ℝ) 1 := by
    rcases k.continuous.strictMono_of_inj k.injective with inc | dec
    · exact ⟨lt_of_le_of_lt (k 0).property.1 (inc low),lt_of_lt_of_le (inc high) (k 1).property.2⟩
    · exact ⟨lt_of_le_of_lt (k 1).property.1 (dec high),lt_of_lt_of_le (dec low) (k 0).property.2⟩
  refine ⟨_,inside,(hh _).symm.trans (?_ : (h (k m)).val = A.param (1/2,e.coordinate))⟩
  change (h (h.symm _)).val = _
  rw [h.apply_symm_apply]
  exact hg m

/-- Two bands with matching bases can use the same two core endpoints. The
comparison coordinates can be chosen to agree with the original ones on any
prescribed closed middle strip. -/
theorem exists_reparam_matching_core_ends (A B : Band) (e f : Base)
    (bottom : A.base e = B.base .bottom) (top : A.base f = B.base .top)
    {δ : ℝ} (hδ : 0 < δ) (gap : δ < 1/2) :
    ∃ φ : BandReparam, (B.reparam φ).param (1/2,0) = A.param (1/2,e.coordinate) ∧
      (B.reparam φ).param (1/2,1) = A.param (1/2,f.coordinate) ∧
      ∀ p : ℝ × ℝ, p.2 ∈ Icc δ (1-δ) → φ.toFun p = p := by
  obtain ⟨a,ha,ea⟩ := exists_width_of_base_eq A B e .bottom bottom
  obtain ⟨b,hb,eb⟩ := exists_width_of_base_eq A B f .top top
  obtain ⟨φ,left,right,mid⟩ := B.exists_reparam_core_ends ha hb hδ gap
  exact ⟨φ,left.trans ea,right.trans eb,mid⟩

end Turaev94.RibbonGraphs.Band

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Function

/-- Move the core endpoint at a free port to the standard midpoint while keeping
physical height at every material parameter. Outside the specified physical collar,
and on the far half of the parameter square, the entire chart is unchanged. -/
theorem exists_reparam_free_end_preserving_height (G : RibbonSurface k l)
    (plane : Base) (i : Fin (plane.slots k l)) {ε : ℝ} (hε : 0 < ε) :
    let endpt := G.freeEnd plane i
    let B := G.band endpt.1
    ∃ φ : BandReparam,
      (B.reparam φ).param (1/2,endpt.2.coordinate) = ((i.val : ℝ)+1,0,plane.coordinate) ∧
      ∀ p ∈ unitSquare, ((B.reparam φ).param p).2.2 = (B.param p).2.2 ∧
        (ε ≤ plane.atDistance (B.param p).2.2 ∨ 1/2 ≤ endpt.2.atDistance p.2 → φ.toFun p = p) := by
  let edge := (G.freeEnd plane i).2
  let B := G.band (G.freeEnd plane i).1
  obtain ⟨a,ha,hit⟩ := Band.exists_width_of_base_eq (verticalBand i .bottom) B plane edge
    ((verticalBand_base i .bottom plane).trans (G.base_freeEnd plane i).symm)
  have midpoint : B.param (a,edge.coordinate) = ((i.val : ℝ)+1,0,plane.coordinate) := by
    rw [hit]
    change rectangleParam i (1/2,plane.coordinate) = _
    rw [rectangleParam_apply]
    congr 1
    ring
  obtain ⟨v,hv,norm⟩ := G.exists_freeEnd_height_reparam plane i
  obtain ⟨g,d,hd,gs,properties⟩ := norm v le_rfl
  let L : IntervalReparam :=
    ⟨g,gs,fun x hx ↦ (properties x hx).1,fun x hx ↦ (properties x hx).2.1⟩
  obtain ⟨f,fs,inverse⟩ := exists_smooth_interval_family_inverse L.smooth L.at_zero L.at_one L.positive
  let F : IntervalReparam := ⟨f,fs,fun x hx ↦ (inverse x hx).1,fun x hx ↦ (inverse x hx).2.2.2⟩
  let δ := min (min d (ε/v)) (1/2)
  have pos : 0 < δ := lt_min (lt_min hd (div_pos hε hv)) (by norm_num)
  obtain ⟨W,center,away⟩ := Band.exists_width_change ha pos
  let φ := (F.fromBase edge).longitudinalEdges.trans (collarReparam edge L W)
  have applyφ (x t : ℝ) :
      let z := F.toFun (x,edge.atDistance t)
      let u := W.toFun (z,x)
      φ.toFun (x,t) = (u,edge.atDistance (L.toFun (u,z))) := by
    change (collarReparam edge L W).toFun (x,edge.atDistance (F.toFun (x,edge.atDistance t))) = _
    rw [collarReparam_apply,edge.atDistance_involutive]
  have mid : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have atBase : edge.atDistance edge.coordinate = 0 := edge.atDistance_zero ▸ edge.atDistance_involutive 0
  refine ⟨φ,?_,?_⟩
  · change B.param (φ.toFun (1/2,edge.coordinate)) = _
    rw [applyφ,atBase,F.at_zero _ mid,center,L.at_zero _ (Ioo_subset_Icc_self ha),edge.atDistance_zero]
    exact midpoint
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    let r := edge.atDistance t
    let z := F.toFun (x,r)
    let u := W.toFun (z,x)
    have hr := edge.mapsTo_atDistance ht
    have hz : z ∈ Icc 0 1 := (F.bijective x hx).mapsTo hr
    have hu := (W.bijective z hz).mapsTo hx
    have back : L.toFun (x,z) = r := (inverse x hx).2.2.1 hr
    have original : edge.atDistance (L.toFun (x,z)) = t := back ▸ edge.atDistance_involutive t
    have changePoint : φ.toFun (x,t) = (u,edge.atDistance (L.toFun (u,z))) := applyφ x t
    by_cases large : δ ≤ z
    · have eq : φ.toFun (x,t) = (x,t) := by rw [changePoint,show u = x from away z x large,original]
      exact ⟨congrArg (fun q ↦ (B.param q).2.2) eq,fun _ ↦ eq⟩
    · have small := lt_of_not_ge large
      have hzd : z ∈ Icc 0 d := ⟨hz.1,small.le.trans ((min_le_left ..).trans (min_le_left ..))⟩
      have atHeight (y : ℝ) (hy : y ∈ Icc 0 1) :
          plane.atDistance (B.param (y,edge.atDistance (L.toFun (y,z)))).2.2 = v*z :=
        (properties y hy).2.2.1 z hzd
      have old := atHeight x hx
      rw [original] at old
      constructor
      · change (B.param (φ.toFun (x,t))).2.2 = _
        rw [changePoint]
        exact plane.atDistance_involutive.injective ((atHeight u hu).trans old.symm)
      · rintro (physical|parameter)
        · have bound : z < ε/v := small.trans_le ((min_le_left ..).trans (min_le_right ..))
          exact ((lt_div_iff₀ hv).mp bound |>.not_ge (mul_comm v z ▸ old ▸ physical)).elim
        · have eq : L.toFun (x,r) = r := (properties x hx).2.2.2 r ⟨parameter,hr.2⟩
          have same : r = z := (L.bijective x hx).injOn hr hz (eq.trans back.symm)
          exact (small.not_ge ((min_le_right ..).trans (same ▸ parameter))).elim

private theorem freeEnd_eq_slot {G : RibbonSurface k l} {plane side : Base}
    {i : Fin (plane.slots k l)} {j : Fin (side.slots k l)}
    (h : G.freeEnd plane i = G.freeEnd side j) : plane = side ∧ i.val = j.val := by
  have ports := G.ends.symm.injective h
  cases plane <;> cases side <;> cases ports <;> exact ⟨rfl,rfl⟩

/-- Choose the charts of all bands simultaneously. All material heights are unchanged;
each chart agrees with the original throughout the closed middle slab. -/
theorem exists_reparam_free_ends_preserving_height (G : RibbonSurface k l) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Fin G.bands → BandReparam,
      (∀ b p, p ∈ unitSquare →
        (((G.band b).reparam (φ b)).param p).2.2 = ((G.band b).param p).2.2 ∧
        (((G.band b).param p).2.2 ∈ Icc ε (1-ε) → (φ b).toFun p = p)) ∧
      ∀ (plane : Base) (i : Fin (plane.slots k l)),
        let endpt := G.freeEnd plane i
        ((G.band endpt.1).reparam (φ endpt.1)).param (1/2,endpt.2.coordinate) =
          ((i.val : ℝ)+1,0,plane.coordinate) := by
  classical
  have one (b : Fin G.bands) (a : Base) : ∃ ψ : BandReparam,
      (∀ p ∈ unitSquare, (((G.band b).reparam ψ).param p).2.2 = ((G.band b).param p).2.2 ∧
        (((G.band b).param p).2.2 ∈ Icc ε (1-ε) ∨ 1/2 ≤ a.atDistance p.2 → ψ.toFun p = p)) ∧
      ∀ (side : Base) (j : Fin (side.slots k l)), G.freeEnd side j = (b,a) →
        ((G.band b).reparam ψ).param (1/2,a.coordinate) = ((j.val : ℝ)+1,0,side.coordinate) := by
    by_cases slot : ∃ (side : Base) (j : Fin (side.slots k l)), G.freeEnd side j = (b,a)
    · obtain ⟨side,j,hj⟩ := slot
      obtain ⟨ψ,hit,keep⟩ := G.exists_reparam_free_end_preserving_height side j hε
      rw [hj] at hit keep
      refine ⟨ψ,fun p hp ↦ ⟨(keep p hp).1,fun cut ↦ (keep p hp).2 ?_⟩,?_⟩
      · exact cut.imp (fun hz ↦ by cases side <;> simp only [Base.atDistance, Base.coordinate,
          Base.inwardSign] <;> linarith only [hz.1,hz.2]) id
      · intro side' j' h'
        obtain ⟨rfl,he⟩ := freeEnd_eq_slot (hj.trans h'.symm)
        exact Fin.ext he ▸ hit
    · exact ⟨BandReparam.refl,fun _ _ ↦ ⟨rfl,fun _ ↦ rfl⟩,fun side j h ↦ (slot ⟨side,j,h⟩).elim⟩
  choose φ keep atSlot using one
  refine ⟨fun b ↦ (φ b .bottom).trans (φ b .top),?_,?_⟩
  · intro b p hp
    have a := keep b .bottom p hp
    have v := keep b .top _ ((φ b .bottom).bijective.mapsTo hp)
    refine ⟨v.1.trans a.1,fun hz ↦ ?_⟩
    change (φ b .top).toFun ((φ b .bottom).toFun p) = p
    rw [a.2 (.inl hz),(keep b .top p hp).2 (.inl hz)]
  · intro plane i
    generalize eq : G.freeEnd plane i = ba
    obtain ⟨b,a⟩ := ba
    have m : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
    cases a with
    | top =>
      change (G.band b).param ((φ b .top).toFun ((φ b .bottom).toFun (1/2,1))) = _
      rw [(keep b .bottom _ ⟨m,right_mem_Icc.mpr zero_le_one⟩).2 (.inr (by norm_num [Base.atDistance,Base.coordinate,Base.inwardSign]))]
      exact atSlot b .top plane i eq
    | bottom =>
      let q := (φ b .bottom).toFun (1/2,0)
      have base : q ∈ Icc (0:ℝ) 1 ×ˢ {(0:ℝ)} :=
        (φ b .bottom).base_image .bottom ▸ mem_image_of_mem _ ⟨m,rfl⟩
      have hz : q.2 = 0 := base.2
      change (G.band b).param ((φ b .top).toFun q) = _
      rw [(keep b .top q ⟨base.1,by rw [hz]; exact left_mem_Icc.mpr zero_le_one⟩).2 (.inr (by
        norm_num [hz,Base.atDistance,Base.coordinate,Base.inwardSign]))]
      exact atSlot b .bottom plane i eq

end Turaev94.RibbonGraphs.RibbonSurface
