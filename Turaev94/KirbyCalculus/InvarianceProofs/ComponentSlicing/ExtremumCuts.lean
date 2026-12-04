/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.StrandMarking
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.CutFibers
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.InverseBranches
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.OrderedCuts
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.CrossingCuts
import all Turaev94.KirbyCalculus.InvarianceProofs.ComponentSlicing.CouponCuts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# One-sided cuts at extrema

A Morse extremum has two local inverse branches on its active side and none on the other.

The private lemmas are taken from the generic slicing proof at commit
`1b209bc`, restricted to the dependencies of the component-marked slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs
open Set Filter
open scoped Topology ContDiff

/-- A positive second derivative gives monotone half intervals inside any
prescribed neighborhood of a critical parameter. -/
private theorem exists_strictAntiOn_strictMonoOn_of_morse_min {h : ℝ → ℝ} {v : ℝ}
    (sm : ContDiff ℝ ∞ h) (crit : deriv h v = 0) (acc : 0 < deriv (deriv h) v)
    {U : Set ℝ} (near : U ∈ 𝓝 v) :
    ∃ a b, a < v ∧ v < b ∧ Icc a b ⊆ U ∧
      (∀ u ∈ Ico a v, deriv h u < 0) ∧ (∀ u ∈ Ioc v b, 0 < deriv h u) ∧
      StrictAntiOn h (Icc a v) ∧ StrictMonoOn h (Icc v b) := by
  have dsm := (contDiff_infty_iff_deriv.mp sm).2
  have pos := (dsm.continuous_deriv (by simp)).continuousAt.eventually
    (lt_mem_nhds acc)
  obtain ⟨δ,hδ,sub⟩ := (nhds_basis_Icc_pos v).mem_iff.mp (inter_mem near pos)
  let a := v - δ
  let b := v + δ
  have av : a < v := sub_lt_self _ hδ
  have vb : v < b := lt_add_of_pos_right _ hδ
  have inc : StrictMonoOn (deriv h) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..) dsm.continuous.continuousOn
      (fun _ hu ↦ (sub (interior_subset hu)).2)
  have neg (u : ℝ) (hu : u ∈ Ico a v) : deriv h u < 0 := by
    rw [← crit]
    exact inc ⟨hu.1,hu.2.le.trans vb.le⟩ ⟨av.le,vb.le⟩ hu.2
  have pos' (u : ℝ) (hu : u ∈ Ioc v b) : 0 < deriv h u := by
    rw [← crit]
    exact inc ⟨av.le,vb.le⟩ ⟨av.le.trans hu.1.le,hu.2⟩ hu.1
  refine ⟨a,b,av,vb,fun _ hu ↦ (sub hu).1,neg,pos',?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc ..) sm.continuous.continuousOn
    rw [interior_Icc]
    exact fun u hu ↦ neg u ⟨hu.1.le,hu.2⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc ..) sm.continuous.continuousOn
    rw [interior_Icc]
    exact fun u hu ↦ pos' u ⟨hu.1,hu.2.le⟩

/-- Every sufficiently close higher level has exactly one preimage on each
side of the minimum. The description includes both interval endpoints. -/
private theorem eventually_two_preimages_of_morse_branches {h : ℝ → ℝ} {a v b : ℝ}
    (av : a < v) (vb : v < b) (cont : Continuous h)
    (left : StrictAntiOn h (Icc a v)) (right : StrictMonoOn h (Icc v b)) :
    ∀ᶠ w in 𝓝[>] (h v), ∃ u ∈ Ico a v, ∃ t ∈ Ioc v b,
      h u = w ∧ h t = w ∧ ∀ y ∈ Icc a b, h y = w ↔ y = u ∨ y = t := by
  have ha := left (left_mem_Icc.mpr av.le) (right_mem_Icc.mpr av.le) av
  have hb := right (left_mem_Icc.mpr vb.le) (right_mem_Icc.mpr vb.le) vb
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with w hw
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' av.le cont.continuousOn
    (show w ∈ Icc (h v) (h a) from ⟨hw.1.le,hw.2.le.trans (min_le_left ..)⟩)
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc vb.le cont.continuousOn
    (show w ∈ Icc (h v) (h b) from ⟨hw.1.le,hw.2.le.trans (min_le_right ..)⟩)
  refine ⟨u,⟨hu.1,hu.2.lt_of_ne (fun e ↦ hw.1.ne (e ▸ eu))⟩,t,
    ⟨ht.1.lt_of_ne (fun e ↦ hw.1.ne (e.symm ▸ et)),ht.2⟩,eu,et,?_⟩
  intro y hy
  constructor
  · intro ey
    rcases le_total y v with le | ge
    · exact Or.inl (left.injOn ⟨hy.1,le⟩ hu (ey.trans eu.symm))
    · exact Or.inr (right.injOn ⟨ge,hy.2⟩ ht (ey.trans et.symm))
  · rintro (rfl | rfl) <;> assumption

/-- The opposite open half-line misses the entire parameter interval. -/
private theorem le_height_of_morse_branches {h : ℝ → ℝ} {a v b : ℝ}
    (av : a ≤ v) (vb : v ≤ b) (left : StrictAntiOn h (Icc a v))
    (right : StrictMonoOn h (Icc v b)) {y : ℝ} (hy : y ∈ Icc a b) : h v ≤ h y := by
  rcases le_total y v with le | ge
  · exact left.antitoneOn ⟨hy.1,le⟩ ⟨av,le_rfl⟩ le
  · exact right.monotoneOn ⟨le_rfl,vb⟩ ⟨ge,hy.2⟩ ge

end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Set Filter
open scoped Topology ContDiff
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

private theorem exists_pair_cut {w : ℝ} {R : Set ℝ} (u v : RegularPoint G)
    (ord : (G.surface.location u.val).1 < (G.surface.location v.val).1)
    (fiber : ∀ q, (G.surface.location q).2 = w ∧ (G.surface.location q).1 ∈ R ↔
      q = u.val ∨ q = v.val) :
    ∃ M : CutContext G w R,
      M.colors = [regularColor G u.val u.property,regularColor G v.val v.property] := by
  apply CutContext.exists_of_regularPoints [u,v] _ (by simpa using ord)
  intro q
  rw [fiber]
  simp [eq_comm]

private theorem signs_of_morse_pair {σ d x u t : ℝ} (nd : d ≠ 0)
    (lo : σ * u < 0) (hi : 0 < σ * t) (nx : x ≠ 0) :
    ((0 < d * u) ↔ (0 < σ * d * x ↔ x < 0)) ∧
    ((0 < d * t) ↔ (0 < σ * d * x ↔ 0 < x)) := by
  simp only [mul_neg_iff,mul_pos_iff] at lo hi ⊢
  grind only

private theorem pair_colors {C : Type*} {σ d x u t : ℝ} (V : C) (nd : d ≠ 0)
    (lo : σ * u < 0) (hi : 0 < σ * t) (nx : x ≠ 0) :
    let U := if 0 < d*u then SignedColor.up V else .down V
    let T := if 0 < d*t then SignedColor.up V else .down V
    (if x < 0 then [T,U] else [U,T]) =
      if 0 < σ*d*x then [.down V,.up V] else [.up V,.down V] := by
  have ⟨hu,ht⟩ := signs_of_morse_pair nd lo hi nx
  dsimp only
  split_ifs <;> first | rfl | exfalso; grind only

private theorem eventually_parameter_in_window (p : G.surface.CorePoint) {R : Set ℝ}
    (closed : IsClosed R)
    (single : ∀ q : G.surface.CorePoint, (G.surface.location q).2 = (G.surface.location p).2 →
      (G.surface.location q).1 ∈ R → q = p) {a b : ℝ} (av : a < p.2.val) (vb : p.2.val < b) :
    ∀ᶠ w in 𝓝 (G.surface.location p).2, ∀ q : G.surface.CorePoint,
      (G.surface.location q).2 = w → (G.surface.location q).1 ∈ R →
        ∃ u ∈ Icc a b, ∃ h, G.surface.corePointAt p.1 u h = q := by
  apply G.surface.eventually_forall_corePoint_of_germ
  intro q hq
  by_cases mem : (G.surface.location q).1 ∈ R
  · obtain rfl := single q hq mem
    filter_upwards [Icc_mem_nhds av vb] with u hu h _
    exact ⟨u,hu,h,rfl⟩
  · have near := (G.surface.contDiff_projectedCore q.1).fst.continuous.continuousAt.preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds mem)
    filter_upwards [near] with u hu h hit
    rw [G.surface.location_corePointAt] at hit
    exact (hu hit).elim

/-- For normalized height `σ * z`, the upper side of a minimum contains a
pair of opposite signed colors and the lower side is empty. -/
private theorem eventually_exists_cutContext_morse_window (D : StandardProjection G)
    (p : G.surface.CorePoint) (inter : G.surface.InteriorParameter p) {a b σ : ℝ}
    (unit : σ ≠ 0) (inside : (G.surface.location p).1 ∈ Ioo a b)
    (single : ∀ q : G.surface.CorePoint, (G.surface.location q).2 = (G.surface.location p).2 →
      (G.surface.location q).1 ∈ Icc a b → q = p)
    (crit : (G.surface.tangent p).2 = 0)
    (acc : 0 < σ * deriv (deriv (G.surface.heightFunction p.1)) p.2.val) :
    let z := (G.surface.location p).2
    let V := strandColor G p.1
    let pair := if 0 < σ * G.surface.direction p.1 * (G.surface.tangent p).1 then
      [SignedColor.down V,.up V] else [.up V,.down V]
    ∀ᶠ w in 𝓝 z, w ≠ z → ∃ M : CutContext G w (Icc a b),
      M.colors = if σ * z < σ * w then pair else [] := by
  let P := G.surface
  let v := p.2.val
  let z := (P.location p).2
  let h := P.heightFunction p.1
  let x (u : ℝ) := (P.projectedCore p.1 u).1
  let H (u : ℝ) := σ * h u
  let vx := (P.tangent p).1
  let d := P.direction p.1
  have sm := P.contDiff_projectedCore p.1
  have hs : ContDiff ℝ ∞ h := sm.snd
  have derH : deriv H = fun u ↦ σ * deriv h u :=
    funext fun u ↦ deriv_const_mul σ (hs.differentiable (by decide) u)
  have accel : 0 < deriv (deriv H) v := by
    rw [derH,deriv_const_mul σ ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by decide) _)]
    exact acc
  have stat : deriv H v = 0 := by rw [derH]; exact mul_eq_zero_of_right _ ((P.deriv_heightFunction p).trans crit)
  have dx (u : ℝ) : deriv x u = (deriv (P.projectedCore p.1) u).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
      (sm.differentiable (by decide) u).hasDerivAt).deriv
  have nv : vx ≠ 0 := fun e ↦ D.regular p (Prod.ext e crit)
  have dc := sm.fst.continuous_deriv (by simp)
  have dxv : deriv x v = vx := dx v
  have sign : ∀ᶠ u in 𝓝 v, (0 < vx → 0 < deriv x u) ∧ (vx < 0 → deriv x u < 0) := by
    rcases lt_or_gt_of_ne nv with hn | hp
    · filter_upwards [dc.continuousAt.eventually_lt continuousAt_const (dxv.trans_lt hn)] with u hu
      exact ⟨fun hp ↦ (hp.asymm hn).elim,fun _ ↦ hu⟩
    · filter_upwards [continuousAt_const.eventually_lt dc.continuousAt (hp.trans_eq dxv.symm)] with u hu
      exact ⟨fun _ ↦ hu,fun hn ↦ (hp.asymm hn).elim⟩
  have adm : ∀ᶠ u in 𝓝 v, P.AdmissibleParameter p.1 u := by
    obtain ⟨r | r,t⟩ := p
    · exact Icc_mem_nhds inter.1 inter.2
    · exact Eventually.of_forall fun _ ↦ trivial
  have within : ∀ᶠ u in 𝓝 v, x u ∈ Ioo a b := sm.fst.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds inside)
  obtain ⟨l,r,lv,vr,good,neg,pos,anti,mono⟩ :=
    exists_strictAntiOn_strictMonoOn_of_morse_min (contDiff_const.mul hs) stat accel
      (adm.and (within.and sign))
  have ex := eventually_parameter_in_window p isClosed_Icc single lv vr
  have two := eventually_nhdsWithin_iff.mp
    (eventually_two_preimages_of_morse_branches lv vr (continuous_const.mul hs.continuous) anti mono)
  have scale : Tendsto (fun w : ℝ ↦ σ * w) (𝓝 z) (𝓝 (H v)) :=
    (continuous_const.mul continuous_id).continuousAt
  have dn : d ≠ 0 := by
    obtain ⟨b | j,t⟩ := p <;> dsimp [d,RibbonSurface.direction] <;> split <;> norm_num
  filter_upwards [ex,scale.eventually two] with w exhaust ht hw
  by_cases filled : σ * z < σ * w
  · rw [ite_eq_left filled]
    obtain ⟨u,hu,t,ht,eu,et,fiber⟩ := ht filled
    have ul : u ∈ Icc l r := ⟨hu.1,hu.2.le.trans vr.le⟩
    have tr : t ∈ Icc l r := ⟨lv.le.trans ht.1.le,ht.2⟩
    let pt y (hy : y ∈ Icc l r) := P.corePointAt p.1 y (good hy).1
    have vel y (hy : y ∈ Icc l r) : (P.tangent (pt y hy)).2 = deriv h y := by
      rw [P.tangent_corePointAt]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
        (sm.differentiable (by decide) y).hasDerivAt).deriv.symm
    have low : σ * (P.tangent (pt u ul)).2 < 0 := by rw [vel u ul,← congrFun derH u]; exact neg u hu
    have high : 0 < σ * (P.tangent (pt t tr)).2 := by rw [vel t tr,← congrFun derH t]; exact pos t ht
    let A : RegularPoint G := ⟨pt u ul,fun e ↦ low.ne (by rw [e,mul_zero])⟩
    let B : RegularPoint G := ⟨pt t tr,fun e ↦ high.ne' (by rw [e,mul_zero])⟩
    have members (q : P.CorePoint) : (P.location q).2 = w ∧ (P.location q).1 ∈ Icc a b ↔
        q = A.val ∨ q = B.val := by
      constructor
      · rintro ⟨hq,hm⟩
        obtain ⟨y,hy,had,rfl⟩ := exhaust q hq hm
        rw [P.location_corePointAt] at hq
        rcases (fiber y hy).mp (congrArg (σ * ·) hq) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact (P.location_corePointAt ..) ▸ And.intro (mul_left_cancel₀ unit eu)
            (Ioo_subset_Icc_self (good ul).2.1)
        · exact (P.location_corePointAt ..) ▸ And.intro (mul_left_cancel₀ unit et)
            (Ioo_subset_Icc_self (good tr).2.1)
    have ut := hu.2.trans ht.1
    rcases lt_or_gt_of_ne nv with xn | xp
    · have ox := strictAntiOn_of_deriv_neg (convex_Icc l r) sm.fst.continuous.continuousOn
          (fun _ hy ↦ (good (interior_subset hy)).2.2.2 xn)
      obtain ⟨M,hm⟩ := exists_pair_cut B A
        (by change (P.location (pt t tr)).1 < (P.location (pt u ul)).1
            rw [P.location_corePointAt,P.location_corePointAt]; exact ox ul tr ut)
        (fun q ↦ (members q).trans or_comm)
      refine ⟨M,hm.trans ?_⟩
      have hc := pair_colors (strandColor G p.1) dn low high nv
      dsimp only at hc
      rw [ite_eq_left xn] at hc
      exact hc
    · have ox := strictMonoOn_of_deriv_pos (convex_Icc l r) sm.fst.continuous.continuousOn
          (fun _ hy ↦ (good (interior_subset hy)).2.2.1 xp)
      obtain ⟨M,hm⟩ := exists_pair_cut A B
        (by change (P.location (pt u ul)).1 < (P.location (pt t tr)).1
            rw [P.location_corePointAt,P.location_corePointAt]; exact ox ul tr ut) members
      refine ⟨M,hm.trans ?_⟩
      have hc := pair_colors (strandColor G p.1) dn low high nv
      dsimp only at hc
      rw [ite_eq_right xp.not_gt] at hc
      exact hc
  · rw [ite_eq_right filled]
    apply CutContext.exists_of_regularPoints [] _ .nil
    intro q
    simp only [List.not_mem_nil,false_and,exists_false, false_iff]
    rintro ⟨hq,hm⟩
    obtain ⟨y,hy,had,rfl⟩ := exhaust q hq hm
    rw [P.location_corePointAt] at hq
    have ge := le_height_of_morse_branches lv.le vr.le anti mono hy
    exact hw (mul_left_cancel₀ unit (le_antisymm (le_of_not_gt filled)
      (ge.trans_eq (congrArg (σ * ·) hq))))

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Filter Set
open scoped Topology
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem colors_cast_height {u v : ℝ} {R : Set ℝ} (h : u = v) (K : CutContext G u R) :
    (h ▸ K : CutContext G v R).colors = K.colors := by subst v; rfl

private theorem eventually_cut_extremum (hg : D.IsGeneric) (p : G.surface.CorePoint)
    (ev : Event G) (kind : ev = .minimum p ∨ ev = .maximum p) (he : ev.Occurs)
    (crit : (G.surface.tangent p).2 = 0) {σ : ℝ} (unit : σ ≠ 0)
    (acc : 0 < σ * deriv (deriv (G.surface.heightFunction p.1)) p.2.val)
    (L : CutContext G (G.surface.location p).2 (Iio (G.surface.location p).1))
    (R : CutContext G (G.surface.location p).2 (Ioi (G.surface.location p).1)) :
    let z := (G.surface.location p).2
    let V := strandColor G p.1
    let pair := if 0 < σ * G.surface.direction p.1 * (G.surface.tangent p).1 then
      [SignedColor.down V,.up V] else [.up V,.down V]
    ∀ᶠ w in 𝓝 z, w ≠ z → ∃ M : CutContext G w univ,
      M.colors = (L.colors ++ (if σ*z < σ*w then pair else [])) ++ R.colors := by
  let P := G.surface
  let z := (P.location p).2
  let x := (P.location p).1
  have atEvent : z ∈ Icc (ev.lower D) (ev.upper D) := by
    rcases kind with rfl | rfl <;> exact ⟨le_rfl,le_rfl⟩
  have pi : P.InteriorParameter p := by rcases kind with rfl | rfl <;> exact he.1
  have inter := interiorParameter_of_height_off_coupons (D := D) (P.core_height_interior pi)
    (fun q hit ↦ by
      have eq := hg.eq_of_height_mem he (f := .coupon q) trivial atEvent hit
      rcases kind with rfl | rfl <;> cases eq)
  have unique (q : P.CorePoint) (hq : P.location q = P.location p) : q = p := by
    by_contra ne
    rcases lt_or_gt_of_ne (D.separated_depth q p ne hq) with h | h
    · exact (hg.crossing_regular (show P.Overcrossing q p from ⟨hq,h⟩)).2 crit
    · exact (hg.crossing_regular (show P.Overcrossing p q from ⟨hq.symm,h⟩)).1 crit
  let xs := (fun q : P.CorePoint ↦ (P.location q).1) '' {q | (P.location q).2 = z}
  have finite : xs.Finite := (hg.finite_level z).image _
  have nh : (xs \ {x})ᶜ ∈ 𝓝 x :=
    (finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
  obtain ⟨δ,pos,avoid⟩ := (nhds_basis_Icc_pos x).mem_iff.mp nh
  let a := x - δ
  let b := x + δ
  have ax : a < x := sub_lt_self _ pos
  have xb : x < b := lt_add_of_pos_right _ pos
  have onlyX (q : P.CorePoint) (hq : (P.location q).2 = z) (hit : (P.location q).1 ∈ Icc a b) :
      (P.location q).1 = x := by
    by_contra ne
    exact avoid hit ⟨⟨q,hq,rfl⟩,ne⟩
  have left := L.eventually_exists_exterior (a := a) .bottom
    (fun q h ↦ inter q ((L.complete q).mp h).1) (fun q hq eq ↦ by
      have eq' := onlyX q hq (eq.symm ▸ left_mem_Icc.mpr (ax.trans xb).le)
      exact ax.ne (eq.symm.trans eq')) (fun q hq ↦ by
      rw [L.complete]
      change _ ∧ (P.location q).1 < x ↔ (P.location q).1 < a
      refine ⟨fun h ↦ ?_,fun h ↦ ⟨hq,h.trans ax⟩⟩
      by_contra! no
      exact h.2.ne (onlyX q hq ⟨no,(h.2.trans xb).le⟩))
  have right := R.eventually_exists_exterior (a := b) .top
    (fun q h ↦ inter q ((R.complete q).mp h).1) (fun q hq eq ↦ by
      have eq' := onlyX q hq (eq.symm ▸ right_mem_Icc.mpr (ax.trans xb).le)
      exact xb.ne (eq'.symm.trans eq)) (fun q hq ↦ by
      rw [R.complete]
      change _ ∧ x < (P.location q).1 ↔ b < (P.location q).1
      refine ⟨fun h ↦ ?_,fun h ↦ ⟨hq,xb.trans h⟩⟩
      by_contra! no
      exact h.2.ne' (onlyX q hq ⟨(ax.trans h.2).le,no⟩))
  have mid := eventually_exists_cutContext_morse_window D p pi unit ⟨ax,xb⟩
    (fun q hq hit ↦ unique q (Prod.ext (onlyX q hq hit) hq)) crit acc
  filter_upwards [left,right,mid] with w ⟨L',hl⟩ ⟨R',hr⟩ hm hw
  obtain ⟨M',hm⟩ := hm hw
  obtain ⟨T,hT⟩ := CutContext.exists_glued (ax.trans xb).le L' M' R'
  exact ⟨T,hT.trans (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hl hm) hr)⟩

/-- Both one-sided full cuts of a cup or cap read the boundaries prescribed
by its horizontal slice. -/
private theorem IsGeneric.eventually_exists_cutContext_extremum (hg : D.IsGeneric) (S : HorizontalSlice D)
    {p : G.surface.CorePoint} (he : S.feature.event = .minimum p ∨ S.feature.event = .maximum p)
    (side : Base) :
    let z := (G.surface.location p).2
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ,
      M.colors = side.select S.bottom S.top := by
  obtain ⟨F,L,R⟩ := S
  cases F with
  | crossing _ _ _ _ _ | coupon _ => rcases he with h | h <;> cases h
  | minimum v occ =>
    obtain rfl : v = p := he.elim Event.minimum.inj (by intro h; cases h)
    let z := (G.surface.location v).2
    have center : (z+z)/2 = z := by ring
    let hl : CutContext G z (Iio (G.surface.location v).1) := center ▸ L
    let hr : CutContext G z (Ioi (G.surface.location v).1) := center ▸ R
    have cuts := eventually_cut_extremum hg v (.minimum v) (.inl rfl) occ
      ((G.surface.deriv_heightFunction v).symm.trans occ.2.deriv_eq_zero) one_ne_zero
      (by simpa using hg.min_nondegenerate v occ) hl hr
    have el : hl.colors = L.colors := colors_cast_height center L
    have er : hr.colors = R.colors := colors_cast_height center R
    cases side <;> filter_upwards [cuts.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with w hh hw
    · obtain ⟨M,hM⟩ := hh (ne_of_lt (show w < (G.surface.location v).2 from hw))
      refine ⟨M,?_⟩
      simp only [one_mul,ite_eq_right (not_lt_of_gt (show w < (G.surface.location v).2 from hw)),el,er] at hM
      dsimp only [Base.select,HorizontalSlice.bottom,LocalFeature.read]
      by_cases h : 0 < G.surface.direction v.1 * (G.surface.tangent v).1 <;>
        simpa only [h,ite_true,ite_false] using hM
    · obtain ⟨M,hM⟩ := hh (ne_of_gt (show (G.surface.location v).2 < w from hw))
      refine ⟨M,?_⟩
      simp only [one_mul,ite_eq_left (show (G.surface.location v).2 < w from hw),el,er] at hM
      let V := strandColor G v.1
      dsimp only [Base.select,HorizontalSlice.top]
      by_cases h : 0 < G.surface.direction v.1 * (G.surface.tangent v).1
      · have read : (LocalFeature.minimum v occ).read = ⟨_,_,.ofGenerator (.cup V)⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_left h]
        rw [read]
        rwa [ite_eq_left h] at hM
      · have read : (LocalFeature.minimum v occ).read = ⟨_,_,RibbonWord.cupNeg V⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_right h]
        rw [read]
        rwa [ite_eq_right h] at hM
  | maximum v occ =>
    obtain rfl : v = p := he.elim (by intro h; cases h) Event.maximum.inj
    let z := (G.surface.location v).2
    have center : (z+z)/2 = z := by ring
    let hl : CutContext G z (Iio (G.surface.location v).1) := center ▸ L
    let hr : CutContext G z (Ioi (G.surface.location v).1) := center ▸ R
    have cuts := eventually_cut_extremum hg v (.maximum v) (.inr rfl) occ
      ((G.surface.deriv_heightFunction v).symm.trans occ.2.deriv_eq_zero) (neg_ne_zero.mpr one_ne_zero)
      (by simpa using hg.max_nondegenerate v occ) hl hr
    have el : hl.colors = L.colors := colors_cast_height center L
    have er : hr.colors = R.colors := colors_cast_height center R
    have ne : G.surface.direction v.1 * (G.surface.tangent v).1 ≠ 0 := by
      apply mul_ne_zero
      · obtain ⟨b | j,t⟩ := v <;> dsimp [RibbonSurface.direction] <;> split <;> norm_num
      · exact fun h ↦ D.regular v (Prod.ext h ((G.surface.deriv_heightFunction v).symm.trans
          occ.2.deriv_eq_zero))
    cases side <;> filter_upwards [cuts.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with w hh hw
    · obtain ⟨M,hM⟩ := hh (ne_of_lt (show w < (G.surface.location v).2 from hw))
      refine ⟨M,?_⟩
      have lower : w < (G.surface.location v).2 := hw
      dsimp only [Base.select,HorizontalSlice.bottom,LocalFeature.read]
      rcases lt_or_gt_of_ne ne with hn | hp
      · simpa [lower,hn,hn.not_gt,el,er] using hM
      · simpa [lower,hp,hp.not_gt,el,er] using hM
    · obtain ⟨M,hM⟩ := hh (ne_of_gt (show (G.surface.location v).2 < w from hw))
      refine ⟨M,?_⟩
      simp only [neg_one_mul,neg_lt_neg_iff,ite_eq_right (not_lt_of_gt (show (G.surface.location v).2 < w from hw)),el,er] at hM
      let V := strandColor G v.1
      dsimp only [Base.select,HorizontalSlice.top]
      by_cases h : 0 < G.surface.direction v.1 * (G.surface.tangent v).1
      · have read : (LocalFeature.maximum v occ).read = ⟨_,_,.ofGenerator (.cap V)⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_left h]
        rw [read]
        exact hM
      · have read : (LocalFeature.maximum v occ).read = ⟨_,_,RibbonWord.capNeg V⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_right h]
        rw [read]
        exact hM

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs.StandardProjection
open CategoryTheory Set
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {H : ColoredRibbonSurface C s t} {D : StandardProjection H}

/-- A generic graph diagram admits a complete slicing, including both free
collars and every coupon base. -/
private theorem IsGeneric.nonempty_slicedProjection (hg : D.IsGeneric) : Nonempty D.SlicedProjection := by
  apply hg.nonempty_slicedProjection_of_one_sided_cuts
  intro S side
  cases he : S.feature.event with
  | crossing p q =>
    have cuts := hg.eventually_exists_cutContext_crossing S he side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts
  | minimum p =>
    have cuts := hg.eventually_exists_cutContext_extremum S (.inl he) side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts
  | maximum p =>
    have cuts := hg.eventually_exists_cutContext_extremum S (.inr he) side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper] using cuts
  | coupon q =>
    have cuts := hg.eventually_exists_cutContext_coupon S he side
    cases side <;> simpa only [Base.select,he,Event.lower,Event.upper,CouponFrame.baseHeight] using cuts

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection
open scoped StrandMark

/-- A generic drawing of a closed graph has a complete slicing recording each piece number. -/
theorem nonempty_markedSlicedProjection {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    (hg : D.IsGeneric) : Nonempty (markedDrawing G D).SlicedProjection :=
  (isGeneric_markedDrawing G hg).nonempty_slicedProjection

end Turaev94.KirbyCalculus
