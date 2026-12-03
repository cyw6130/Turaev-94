/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.CouponCutsBranches
public import Turaev94.RibbonGraphs.ProjectionProofs.CouponCutsExterior
import Mathlib.Data.List.OfFn

/-!
# The complete signed cuts below and above a coupon

The inverse branch at every port gives precisely the portion of the cut
inside the width of the frame. Its order and colors agree with the slot list.
The exterior contexts extend from the middle of the frame to the chosen base.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Filter Set
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- The signed cut inside the frame width, sampled from the exterior side,
is the typed boundary of the coupon label. -/
theorem IsGeneric.eventually_exists_cutContext_coupon_base (hg : D.IsGeneric)
    (q : Fin G.surface.coupons) (side : Base) :
    let F := D.frame q
    let z := F.baseHeight side
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w (Icc F.left F.right),
      M.colors = G.surface.couponBoundary G.bandColor q side := by
  let P := G.surface
  let F := D.frame q
  let R := Icc F.left F.right
  let z := F.baseHeight side
  let p := P.couponCorePoint q side
  choose f cont fz left right adm using hg.exists_couponCorePoint_height_inverse q side
  let x (i : Fin (P.arity q side)) (w : ℝ) := (P.projectedCore (p i).1 (f i w)).1
  have cx i : ContinuousAt (x i) z := (P.contDiff_projectedCore _).fst.continuous.continuousAt.comp (cont i)
  have xz i : x i z = (P.location (p i)).1 := congrArg (fun u ↦ (P.projectedCore (p i).1 u).1) (fz i)
  have inside i : ∀ᶠ w in 𝓝 z, x i w ∈ R :=
    by
      have h : ∀ᶠ w in 𝓝 z, x i w ∈ Ioo F.left F.right :=
        (cx i).preimage_mem_nhds (isOpen_Ioo.mem_nhds ((xz i).symm ▸ (D.couponCorePoint_location q side i).1))
      exact h.mono fun _ hw ↦ Ioo_subset_Icc_self hw
  have ord (i j : Fin (P.arity q side)) : ∀ᶠ w in 𝓝 z, i < j → x i w < x j w := by
    by_cases hij : i < j
    · have h : x i z < x j z := by rw [xz,xz]; exact D.strictMono_couponCorePoint q side hij
      exact ((cx i).eventually_lt (cx j) h).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  let vel i w := deriv (P.heightFunction (p i).1) (f i w)
  have sg i : ∀ᶠ w in 𝓝 z, vel i w ≠ 0 ∧
      (0 < P.direction (p i).1 * vel i w ↔ 0 < P.direction (p i).1 * (P.tangent (p i)).2) := by
    have vz : vel i z = (P.tangent (p i)).2 := by
      dsimp only [vel]; rw [fz]; exact P.deriv_heightFunction _
    have cv : ContinuousAt (vel i) z :=
      ((P.contDiff_projectedCore _).snd.continuous_deriv (by simp)).continuousAt.comp (cont i)
    have nz := (hg.couponCorePoint_tangent q side i).1
    let d := P.direction (p i).1
    have dn : d ≠ 0 := by change (if _ then (1 : ℝ) else -1) ≠ 0; split <;> norm_num
    have cd : ContinuousAt (fun w ↦ d * vel i w) z := continuousAt_const.mul cv
    refine (cv.eventually_ne (vz ▸ nz)).and ?_
    rw [← vz]
    rcases lt_or_gt_of_ne (mul_ne_zero dn (vz ▸ nz)) with h | h
    · exact (cd.eventually_lt continuousAt_const h).mono fun _ hw ↦ iff_of_false hw.not_gt h.not_gt
    · exact (continuousAt_const.eventually_lt cd h).mono fun _ hw ↦ iff_of_true hw h
  let Q (v : P.CorePoint) := (P.location v).1 ∈ R → ∃ i,
    P.coreCurve v.1 v.2.val = P.coreCurve (p i).1 (f i (P.location v).2)
  have exhaust := P.eventually_forall_corePoint_of_germ Q (z := z) (by
    intro v hv
    by_cases hit : (P.location v).1 ∈ R
    · have hz : z ∈ Icc F.bottom F.top := by
        cases side <;> exact ⟨by first | rfl | exact F.height_pos.le,by first | rfl | exact F.height_pos.le⟩
      obtain ⟨e,i,eq⟩ := D.exists_couponCorePoint_of_mem_rectangle q v ⟨hit,hv ▸ hz⟩
      have same : e = side := by
        have hh := ((D.couponCorePoint_location q e i).2.symm.trans
          (congrArg (fun k ↦ (P.location k).2) eq)).trans hv
        cases e <;> cases side <;> first | rfl | exact (F.height_pos.ne hh).elim | exact (F.height_pos.ne' hh).elim
      subst e
      subst v
      filter_upwards [left i] with u hu h _
      refine ⟨i,?_⟩
      rw [P.location_corePointAt]
      exact (P.coreCurve_corePointAt _ u h).trans (congrArg (P.coreCurve (p i).1) hu.symm)
    · have near := (P.contDiff_projectedCore v.1).fst.continuous.continuousAt.preimage_mem_nhds
          (isClosed_Icc.isOpen_compl.mem_nhds hit)
      filter_upwards [near] with u hu h hx
      rw [P.location_corePointAt] at hx
      exact (hu hx).elim)
  have near := exhaust.and ((eventually_all.mpr inside).and ((eventually_all.mpr right).and
    ((eventually_all.mpr sg).and (eventually_all.mpr fun i ↦ eventually_all.mpr (ord i)))))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,eventually_all.mpr adm]
    with w ⟨ex,hw,hr,hs,ho⟩ ha
  let g i : P.CorePoint := ⟨(p i).1,f i w,ha i⟩
  have regular i : (P.tangent (g i)).2 ≠ 0 := P.deriv_heightFunction (g i) ▸ (hs i).1
  let gs i : RegularPoint G := ⟨g i,regular i⟩
  obtain ⟨M,hM⟩ := CutContext.exists_of_regularPoints (z := w) (R := R) (List.ofFn gs) (by
    intro v
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨hr i,hw i⟩
    · rintro ⟨hv,hx⟩
      obtain ⟨i,he⟩ := ex v hv hx
      rw [hv] at he
      exact ⟨gs i,List.mem_ofFn.mpr ⟨i,rfl⟩,P.injective_corePoint he.symm⟩)
    (List.pairwise_ofFn.mpr fun {i j} ↦ ho i j)
  refine ⟨M,hM.trans ?_⟩
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change regularColor G (g i) (regular i) = _
  rw [← hg.regularColor_couponCorePoint q side i]
  unfold regularColor
  exact if_congr (P.deriv_heightFunction (g i) ▸ (hs i).2) rfl rfl

/-- The left and right lists continued from the middle together with the incident
ports give the complete cut on the indicated exterior side of the coupon. -/
theorem IsGeneric.eventually_exists_cutContext_coupon (hg : D.IsGeneric) (S : HorizontalSlice D)
    {q : Fin G.surface.coupons} (he : S.feature.event = .coupon q) (side : Base) :
    let z := (D.frame q).baseHeight side
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ,
      M.colors = side.select S.bottom S.top := by
  obtain ⟨F,L,R⟩ := S
  cases F with
  | minimum _ _ | maximum _ _ | crossing _ _ _ _ _ => cases he
  | coupon j =>
    cases he
    let F := D.frame q
    let z := F.baseHeight side
    have center := Event.center_mem D (.coupon q)
    have hz : z ∈ Icc F.bottom F.top := by
      cases side <;> exact ⟨by first | rfl | exact F.height_pos.le,by first | rfl | exact F.height_pos.le⟩
    have left := hg.eventually_exists_coupon_exterior q .bottom center hz L
    have right := hg.eventually_exists_coupon_exterior q .top center hz R
    filter_upwards [left.filter_mono nhdsWithin_le_nhds,right.filter_mono nhdsWithin_le_nhds,
      hg.eventually_exists_cutContext_coupon_base q side] with w ⟨L',hl⟩ ⟨R',hr⟩ ⟨M',hm⟩
    obtain ⟨T,hT⟩ := CutContext.exists_glued F.width_pos.le L' M' R'
    refine ⟨T,?_⟩
    have eq := hT.trans (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hl hm) hr)
    cases side <;> exact eq

end Turaev94.RibbonGraphs.StandardProjection
