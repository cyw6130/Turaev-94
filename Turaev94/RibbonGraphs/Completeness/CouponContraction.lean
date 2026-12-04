/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponBall
public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shrinking a coupon and its incident ribbons in a ball

A smooth radial map scales the inner half-ball uniformly and fixes the complement of the
outer ball. Its inverse is smooth in time and position, including at the center. Applying the
ambient isotopy to the entire colored surface carries the ordered attachments along with it.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set Filter CategoryTheory
open scoped ContDiff Topology

noncomputable section

private def weight (r : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((r ^ 2 - u) / (r ^ 2 - (r/2) ^ 2))

private theorem weight_antitone (r : ℝ) : Antitone (weight r) := by
  intro x y h
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (sub_le_sub_left h _) (by nlinarith only [sq_nonneg r])

private def scale (r ε t u : ℝ) : ℝ :=
  1 - ((1-ε) * Real.smoothTransition t) * weight r u

private theorem scale_smooth (r ε : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ scale r ε p.1 p.2) := by
  unfold scale weight
  fun_prop

private theorem scale_pos {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (r t u : ℝ) :
    0 < scale r ε t u := by
  have h := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (sub_nonneg.mpr hε.2)
  have k := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((r^2-u)/(r^2-(r/2)^2)))
    (mul_nonneg (sub_nonneg.mpr hε.2) (Real.smoothTransition.nonneg t))
  unfold scale weight
  linarith only [hε.1, h, k]

private def squareImage (r ε t u : ℝ) : ℝ := u * scale r ε t u ^ 2

private theorem squareImage_deriv_pos {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (t u : ℝ) : 0 < deriv (squareImage r ε t) u := by
  have sm := (scale_smooth r ε).comp (contDiff_prodMk_right t)
  have ds : HasDerivAt (scale r ε t) (deriv (scale r ε t) u) u :=
    (sm.differentiable (by decide) u).hasDerivAt
  rw [show deriv (squareImage r ε t) u = _ from ((hasDerivAt_id u).mul (ds.pow 2)).deriv]
  have pos := scale_pos hε r t u
  by_cases hu : 0 ≤ u
  · have mono : Monotone (scale r ε t) := fun _ _ h ↦ sub_le_sub_left
      (mul_le_mul_of_nonneg_left (weight_antitone r h)
        (mul_nonneg (sub_nonneg.mpr hε.2) (Real.smoothTransition.nonneg t))) _
    have nonneg := mono.deriv_nonneg (x := u)
    dsimp only [id_eq]
    simp only [Pi.pow_apply]
    positivity
  · have hden : 0 < r^2-(r/2)^2 := by nlinarith only [sq_pos_of_pos hr]
    have local_eq : scale r ε t =ᶠ[𝓝 u] fun _ ↦ 1 - (1-ε)*Real.smoothTransition t := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge hu)] with v hv
      have h : weight r v = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr
        (by nlinarith only [hv, sq_nonneg (r/2)]))
      simp only [scale, h, mul_one]
    rw [local_eq.deriv_eq, deriv_const]
    simpa using sq_pos_of_pos pos

private theorem squareImage_bijective {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (t : ℝ) : Function.Bijective (squareImage r ε t) := by
  have sm := contDiff_id.mul (((scale_smooth r ε).comp (contDiff_prodMk_right t)).pow 2)
  refine ⟨(strictMono_of_deriv_pos (squareImage_deriv_pos hr hε t)).injective, ?_⟩
  intro y
  have hden : 0 < r^2-(r/2)^2 := by nlinarith only [sq_pos_of_pos hr]
  have inside {u : ℝ} (hu : u ≤ 0) : weight r u = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by nlinarith only [hu, sq_nonneg (r/2)]))
  have outer {u : ℝ} (hu : r^2 ≤ u) : squareImage r ε t u = u := by
    have h : weight r u = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) hden.le)
    simp only [squareImage, scale, h, mul_zero, sub_zero, one_pow, mul_one]
  by_cases hy : y ≤ 0
  · let a := scale r ε t 0
    have ha : 0 < a := scale_pos hε r t 0
    refine ⟨y / a^2, ?_⟩
    have eq : scale r ε t (y/a^2) = a := by
      change 1 - _ * weight r (y/a^2) = 1 - _ * weight r 0
      rw [inside (div_nonpos_of_nonpos_of_nonneg hy (sq_nonneg a)), inside le_rfl]
    exact (congrArg (fun b : ℝ ↦ y / a^2 * b^2) eq).trans (div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'))
  · let b := max y (r^2)
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (a := 0) (b := b)
      ((sq_nonneg r).trans (le_max_right ..)) sm.continuous.continuousOn
      (show y ∈ Icc (squareImage r ε t 0) (squareImage r ε t b) by
        rw [outer (le_max_right ..)]
        exact ⟨by simpa only [squareImage, zero_mul] using (le_of_not_ge hy), le_max_left ..⟩)
    exact ⟨u, hu⟩

private theorem exists_smooth_inverse_squareImage {r ε : ℝ} (hr : 0 < r) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t u, squareImage r ε t (g (t,u)) = u := by
  let g (p : ℝ × ℝ) := (Equiv.ofBijective _ (squareImage_bijective hr hε p.1)).symm p.2
  have hg (p : ℝ × ℝ) : squareImage r ε p.1 (g p) = p.2 :=
    (Equiv.ofBijective _ (squareImage_bijective hr hε p.1)).apply_symm_apply _
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun p ↦ ?_), fun t u ↦ hg (t,u)⟩
  let F (q : (ℝ × ℝ) × ℝ) := squareImage r ε q.1.1 q.2 - q.1.2
  have sm : ContDiff ℝ ∞ F := by
    unfold F squareImage
    exact (contDiff_snd.mul (((scale_smooth r ε).comp (contDiff_fst.fst.prodMk contDiff_snd)).pow 2)).sub contDiff_fst.snd
  let x := (p, g p)
  let A := fderiv ℝ F x ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have dv := ((sm.differentiable (by decide) x).hasFDerivAt.comp_hasDerivAt (g p)
    ((hasDerivAt_const (g p) p).prodMk (hasDerivAt_id (g p)))).deriv
  have hp : A 1 ≠ 0 := by
    change fderiv ℝ F x (0,1) ≠ 0
    rw [← dv]
    change deriv (fun u ↦ squareImage r ε p.1 u - p.2) (g p) ≠ 0
    rw [deriv_sub_const]
    exact (squareImage_deriv_pos hr hε ..).ne'
  have ker : A.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun u hu ↦ by
    have h := A.map_smul u (1 : ℝ)
    change A u = 0 at hu
    simp only [smul_eq_mul, mul_one, hu] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hp
  have inv : A.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective A ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))),
    ContinuousLinearEquiv.coe_ofBijective ..⟩
  have eq := sm.contDiffAt.eventually_apply_implicitFunction (u := x) (by decide) inv
  apply (sm.contDiffAt.contDiffAt_implicitFunction (u := x) (by decide) inv).congr_of_eventuallyEq
  filter_upwards [eq] with q hq
  apply (squareImage_bijective hr hε q.1).injective
  change squareImage r ε q.1 _ - q.2 = squareImage r ε p.1 (g p) - p.2 at hq
  rw [hg, sub_self] at hq
  exact (hg q).trans (sub_eq_zero.mp hq).symm

/-- Contract the inner half of a ball by any prescribed positive factor at most one.
The same ambient isotopy acts on every strand passing through the surrounding shell. -/
theorem exists_isotopy_contract_ball (c : FrameSpace) {r ε : ℝ} (hr : 0 < r)
    (hc : r < c 2 ∧ c 2 < 1-r) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ J : AmbientIsotopy, J.Collared ∧
      Function.LeftInverse J.symm.endpoint J.endpoint ∧
      Function.RightInverse J.symm.endpoint J.endpoint ∧
      (∀ p, ‖coordinates p - c‖ ≤ r/2 →
        coordinates (J.endpoint p) = c + ε • (coordinates p - c)) ∧
      ∀ t p, r ≤ ‖coordinates p - c‖ → J.forward (t,p) = p := by
  obtain ⟨g, smooth, inv⟩ := exists_smooth_inverse_squareImage hr hε
  let f (t : ℝ) (v : FrameSpace) := scale r ε t (‖v‖^2) • v
  let b (t : ℝ) (v : FrameSpace) := (scale r ε t (g (t, ‖v‖^2)))⁻¹ • v
  have norm_f (t v) : ‖f t v‖^2 = squareImage r ε t (‖v‖^2) := by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (scale_pos hε ..).le, mul_pow, mul_comm]
    rfl
  have bf (t v) : b t (f t v) = v := by
    have e := (squareImage_bijective hr hε t).injective (inv t (‖f t v‖^2) |>.trans (norm_f t v))
    simp only [b, e, f, inv_smul_smul₀ (scale_pos hε ..).ne']
  have fb (t v) : f t (b t v) = v := by
    let u := g (t, ‖v‖^2)
    have he : u * scale r ε t u ^ 2 = ‖v‖^2 := inv t _
    have hn : ‖b t v‖^2 = u := by
      dsimp only [b]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (scale_pos hε ..)).le, mul_pow]
      change (scale r ε t u)⁻¹ ^ 2 * ‖v‖^2 = u
      rw [← he]
      field_simp [(scale_pos hε r t u).ne']
    change scale r ε t (‖b t v‖^2) • b t v = v
    rw [hn]
    exact smul_inv_smul₀ (scale_pos hε r t u).ne' v
  have out (t : ℝ) (v : FrameSpace) (h : r ≤ ‖v‖) : f t v = v := by
    have e : weight r (‖v‖^2) = 0 := cutoff_outer hr h
    simp only [f, scale, e, mul_zero, sub_zero, one_smul]
  have out_b (t : ℝ) (v : FrameSpace) (h : r ≤ ‖v‖) : b t v = v := by
    simpa only [out t v h] using bf t v
  let act (F : ℝ → FrameSpace → FrameSpace) (q : ℝ × Space) :=
    ambientPoint (c + F q.1 (coordinates q.2 - c))
  have coord (F t p) : coordinates (act F (t,p)) = c + F t (coordinates p - c) :=
    coordinates_ambientPoint _
  have cancel (F H : ℝ → FrameSpace → FrameSpace) (h : ∀ t v, H t (F t v) = v) (t p) :
      act H (t,act F (t,p)) = p := by
    simp only [act, coordinates_ambientPoint, add_sub_cancel_left, h, add_sub_cancel,
      ambientPoint_coordinates]
  have bound (v : FrameSpace) : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
  have maps (F H : ℝ → FrameSpace → FrameSpace) (left : ∀ t v, H t (F t v) = v)
      (outer : ∀ t v, r ≤ ‖v‖ → F t v = v) (outer' : ∀ t v, r ≤ ‖v‖ → H t v = v) (t : ℝ) :
      MapsTo (fun p ↦ act F (t,p)) slab slab := by
    intro p hp
    let v := coordinates p - c
    by_cases h : r ≤ ‖v‖
    · change ambientPoint (c + F t v) ∈ slab
      simpa only [outer t v h, v, add_sub_cancel, ambientPoint_coordinates] using hp
    · have h' : ‖F t v‖ < r := by
        by_contra! Hfar
        have eq := (left t v).symm.trans (outer' t _ Hfar)
        exact h (eq.symm ▸ Hfar)
      obtain ⟨l,u⟩ := abs_le.mp (bound (F t v))
      change 0 ≤ c 2 + F t v 2 ∧ c 2 + F t v 2 ≤ 1
      constructor <;> linarith only [l,u,h',hc.1,hc.2]
  have fixed (t p) (h : r ≤ ‖coordinates p - c‖) : act f (t,p) = p := by
    simp only [act, out t _ h, add_sub_cancel, ambientPoint_coordinates]
  have wall (p : Space) : p.2.2 ≤ c 2-r ∨ c 2+r ≤ p.2.2 → r ≤ ‖coordinates p - c‖ := by
    intro hp
    obtain ⟨l,u⟩ := abs_le.mp (bound (coordinates p - c))
    change -_ ≤ p.2.2 - c 2 at l
    change p.2.2 - c 2 ≤ _ at u
    rcases hp with lo | hi
    · linarith only [l,lo]
    · linarith only [u,hi]
  have vsm : ContDiff ℝ ∞ (fun q : ℝ × Space ↦ coordinates q.2 - c) :=
    (contDiff_coordinates.comp contDiff_snd).sub contDiff_const
  let J : AmbientIsotopy := {
    forward := act f
    backward := act b
    smooth := by
      apply contDiff_ambientPoint.comp
      exact contDiff_const.add (((scale_smooth r ε).comp
        (contDiff_fst.prodMk (vsm.norm_sq ℝ))).smul vsm)
    smooth_inv := by
      apply contDiff_ambientPoint.comp
      have ss := (scale_smooth r ε).comp (contDiff_fst.prodMk
        (smooth.comp (contDiff_fst.prodMk (vsm.norm_sq ℝ))))
      exact contDiff_const.add ((ss.inv (fun _ ↦ (scale_pos hε ..).ne')).smul vsm)
    maps_slab := fun t _ ↦ maps f b bf out out_b t
    inv_maps_slab := fun t _ ↦ maps b f fb out_b out t
    left_inv := fun t _ p _ ↦ cancel f b bf t p
    right_inv := fun t _ p _ ↦ cancel b f fb t p
    start := fun p _ ↦ by simp only [act, f, scale, Real.smoothTransition.zero, mul_zero, zero_mul,
      sub_zero, one_smul, add_sub_cancel, ambientPoint_coordinates]
    fixed := fun t _ p hp ↦ fixed t p (wall p (hp.elim
      (fun h ↦ Or.inl (by linarith only [hc.1,h])) (fun h ↦ Or.inr (by linarith only [hc.2,h])))) }
  refine ⟨J, ⟨min (c 2-r) (1-(c 2+r)), lt_min (sub_pos.mpr hc.1) (by linarith only [hc.2]), ?_⟩,
    cancel f b bf 1, cancel b f fb 1, ?_, fixed⟩
  · intro p hp
    apply fixed 1 p
    apply wall
    rcases hp with lo | hi
    · exact Or.inl (lo.le.trans (min_le_left ..))
    · exact Or.inr (by linarith only [hi, min_le_right (c 2-r) (1-(c 2+r))])
  · intro p hp
    change coordinates (act f (1,p)) = _
    have h : weight r (‖coordinates p - c‖^2) = 1 := cutoff_inner hr hp
    simp only [coord, f, scale, Real.smoothTransition.one, mul_one, h, sub_sub_cancel]

private def affineCoord (ε : ℝ) (hε : 0 < ε) (a : ℝ) : ℝ ≃o ℝ where
  toFun x := a + ε * (x-a)
  invFun y := a + (y-a)/ε
  left_inv x := by field_simp; ring
  right_inv y := by field_simp; ring
  map_rel_iff' := by intro x y; simp only [Equiv.coe_fn_mk, add_le_add_iff_left,
    mul_le_mul_iff_right₀ hε, sub_le_sub_iff_right]

/-- The physical midpoint of a flat rectangular coupon in Euclidean coordinates. -/
def center (F : CouponFrame) : FrameSpace :=
  coordinates ((F.left+F.right)/2, F.depth, (F.bottom+F.top)/2)

/-- Uniform contraction of the rectangular frame about its midpoint. -/
def contractedFrame (F : CouponFrame) (ε : ℝ) (hε : 0 < ε) : CouponFrame where
  left := F.center 0 + ε * (F.left-F.center 0)
  right := F.center 0 + ε * (F.right-F.center 0)
  bottom := F.center 2 + ε * (F.bottom-F.center 2)
  top := F.center 2 + ε * (F.top-F.center 2)
  depth := F.depth
  width_pos := add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right F.width_pos _) hε) _
  height_pos := add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right F.height_pos _) hε) _

theorem contractedFrame_height (F : CouponFrame) (ε : ℝ) (hε : 0 < ε) :
    (F.contractedFrame ε hε).top - (F.contractedFrame ε hε).bottom = ε * (F.top-F.bottom) := by
  change (_ + ε * (_ - _)) - (_ + ε * (_ - _)) = _
  ring

theorem contractedFrame_center (F : CouponFrame) (ε : ℝ) (hε : 0 < ε) :
    (F.contractedFrame ε hε).center = F.center := by
  apply congrArg coordinates
  apply Prod.ext
  · change (((F.left+F.right)/2 + ε * (F.left-(F.left+F.right)/2)) +
      ((F.left+F.right)/2 + ε * (F.right-(F.left+F.right)/2)))/2 = _
    change _ = (F.left+F.right)/2
    ring
  · refine Prod.ext ?_ ?_
    · rfl
    · change (((F.bottom+F.top)/2 + ε * (F.bottom-(F.bottom+F.top)/2)) +
        ((F.bottom+F.top)/2 + ε * (F.top-(F.bottom+F.top)/2)))/2 = (F.bottom+F.top)/2
      ring

private theorem realizes_contracted {F : CouponFrame} {P : Coupon} (hf : F.Realizes P)
    {ε : ℝ} (hε : 0 < ε) (J : AmbientIsotopy) (hs : P.support ⊆ slab)
    (acts : ∀ p ∈ P.support, coordinates (J.endpoint p) = F.center + ε • (coordinates p-F.center)) :
    (F.contractedFrame ε hε).Realizes (J.mapCoupon P hs) := by
  let f (i : Fin 3) := affineCoord ε hε (F.center i)
  let A : Space ≃ Space := (f 0).toEquiv.prodCongr ((f 1).toEquiv.prodCongr (f 2).toEquiv)
  have action : EqOn J.endpoint A P.support := fun p hp ↦ congrArg ambientPoint (acts p hp)
  have dep : f 1 F.depth = F.depth := by change F.depth + ε*(F.depth-F.depth) = _; ring
  have between (i : Fin 3) (x l r : ℝ) :
      f i x ∈ Icc (f i l) (f i r) ↔ x ∈ Icc l r :=
    and_congr (f i).le_iff_le (f i).le_iff_le
  constructor
  · change (J.mapPatch P.toSmoothPatch hs).support = _
    rw [J.mapPatch_support, action.image_eq, hf.1]
    ext p
    obtain ⟨v,rfl⟩ := A.surjective p
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
    change (v.1 ∈ Icc F.left F.right ∧ v.2.2 ∈ Icc F.bottom F.top) ∧ v.2.1 = F.depth ↔
      (f 0 v.1 ∈ Icc (f 0 F.left) (f 0 F.right) ∧ f 2 v.2.2 ∈ Icc (f 2 F.bottom) (f 2 F.top)) ∧
        f 1 v.2.1 = F.depth
    rw [between, between, ← dep, (f 1).injective.eq_iff, dep]
  · intro e
    change (J.mapPatch P.toSmoothPatch hs).base e = _
    rw [J.mapPatch_base, (action.mono (P.base_subset_support e)).image_eq, hf.2]
    ext p
    obtain ⟨v,rfl⟩ := A.surjective p
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
    have base : (F.contractedFrame ε hε).baseHeight e = f 2 (F.baseHeight e) := by cases e <;> rfl
    change v.1 ∈ Icc F.left F.right ∧ v.2.1 = F.depth ∧ v.2.2 = F.baseHeight e ↔
      f 0 v.1 ∈ Icc (f 0 F.left) (f 0 F.right) ∧ f 1 v.2.1 = F.depth ∧
        f 2 v.2.2 = (F.contractedFrame ε hε).baseHeight e
    rw [base, between, (f 2).injective.eq_iff, ← dep, (f 1).injective.eq_iff, dep]

/-- Shrink a localized coupon of any arity to height less than a prescribed positive gap.
The new frame realizes the coupon on the transported colored surface, whose matching
includes the ordered band attachments. -/
theorem exists_contracted_coupon {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    (q : Fin G.surface.coupons) (F : CouponFrame) (hf : F.Realizes (G.surface.coupon q))
    {r δ : ℝ} (hr : 0 < r) (hc : r < F.center 2 ∧ F.center 2 < 1-r) (hδ : 0 < δ)
    (small : ∀ p ∈ (G.surface.coupon q).support, ‖coordinates p - F.center‖ ≤ r/2) :
    ∃ (J : AmbientIsotopy) (collar : J.Collared) (F' : CouponFrame),
      let H := J.mapColoredSurface G collar
      F'.Realizes (H.surface.coupon q) ∧ F'.center = F.center ∧ F'.top - F'.bottom < δ/3 ∧
        Nonempty (ColoredMatching J G H) ∧
        ∀ t p, r ≤ ‖coordinates p - F.center‖ → J.forward (t,p) = p := by
  let ε := min 1 (δ / (6 * (F.top-F.bottom)))
  have h : 0 < F.top-F.bottom := sub_pos.mpr F.height_pos
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (div_pos hδ (by positivity)), min_le_left ..⟩
  obtain ⟨J, collar, _, _, inner, outer⟩ := exists_isotopy_contract_ball F.center hr hc hε
  refine ⟨J, collar, F.contractedFrame ε hε.1,
    realizes_contracted hf hε.1 J _ (fun p hp ↦ inner p (small p hp)), contractedFrame_center ..,
    ?_, ⟨J.matching_mapColoredSurface G collar⟩, outer⟩
  rw [contractedFrame_height]
  have he := (le_div_iff₀ (by positivity : 0 < 6 * (F.top-F.bottom))).mp
    (min_le_right 1 (δ / (6 * (F.top-F.bottom))))
  change ε * (6 * (F.top-F.bottom)) ≤ δ at he
  linarith only [he,hδ]

private theorem collared_trans {I J : AmbientIsotopy} (hI : I.Collared) (hJ : J.Collared) :
    (I.trans J).Collared := by
  obtain ⟨a,ha,fa⟩ := hI
  obtain ⟨b,hb,fb⟩ := hJ
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro p hp
  have near (d : ℝ) (h : min a b ≤ d) : p.2.2 < d ∨ 1-d < p.2.2 :=
    hp.imp (fun lo ↦ lo.trans_le h) (fun hi ↦ (sub_le_sub_left h 1).trans_lt hi)
  exact (congrArg J.endpoint (fa p (near a (min_le_left ..)))).trans (fb p (near b (min_le_right ..)))

private theorem compose_contractions {ι : Type*} [DecidableEq ι] (c : ι → FrameSpace)
    (r ε : ι → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < c i 2 ∧ c i 2 < 1-r i)
    (hε : ∀ i, ε i ∈ Ioc (0 : ℝ) 1) (sep : ∀ i j, i ≠ j → r i + r j ≤ dist (c i) (c j))
    (S : Finset ι) :
    ∃ J : AmbientIsotopy, J.Collared ∧
      (∀ i ∈ S, ∀ p, ‖coordinates p-c i‖ ≤ r i/2 →
        coordinates (J.endpoint p) = c i + ε i • (coordinates p-c i)) ∧
      ∀ t p, (∀ i ∈ S, r i ≤ ‖coordinates p-c i‖) → J.forward (t,p) = p := by
  have far {i j : ι} (hne : i ≠ j) {x : FrameSpace} (hx : ‖x-c i‖ ≤ r i/2) :
      r j ≤ ‖x-c j‖ := by
    have triangle := dist_triangle (c i) x (c j)
    rw [dist_comm (c i) x, dist_eq_norm x (c i), dist_eq_norm x (c j)] at triangle
    linarith only [sep i j hne,triangle,hx,hr i]
  induction S using Finset.induction_on with
  | empty => exact ⟨.refl, ⟨1,zero_lt_one,fun _ _ ↦ rfl⟩, by simp, fun _ _ _ ↦ rfl⟩
  | insert i S hi ih =>
    obtain ⟨J,hJ,inJ,outJ⟩ := ih
    obtain ⟨K,hK,_,_,inK,outK⟩ := exists_isotopy_contract_ball (c i) (hr i) (hc i) (hε i)
    refine ⟨J.trans K,collared_trans hJ hK, ?_, ?_⟩
    · intro j hj p hp
      change coordinates (K.endpoint (J.endpoint p)) = _
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [show J.endpoint p = p from outJ 1 p (fun k hk ↦ far (i := j) (j := k)
          (fun e ↦ hi (e.symm ▸ hk)) hp)]
        exact inK p hp
      · have action := inJ j hj p hp
        have radius : ‖coordinates (J.endpoint p)-c j‖ ≤ r j/2 := by
          rw [action, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hε j).1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hε j).2).trans hp
        have fixed := outK 1 (J.endpoint p) (far (i := j) (j := i) (fun e ↦ hi (e ▸ hj)) radius)
        exact (congrArg coordinates fixed).trans action
    · intro t p hp
      change K.forward (t,J.forward (t,p)) = p
      rw [outJ t p (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))]
      exact outK t p (hp i (Finset.mem_insert_self ..))

/-- Simultaneously shrink every flat coupon in disjoint localizing balls. The same ambient
map transports the attached bands. The center ordering becomes a strict ordering of the
entire coupon intervals on the new colored surface. -/
theorem exists_separated_coupon_frames {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (hf : ∀ i, (F i).Realizes (G.surface.coupon i))
    (r : Fin G.surface.coupons → ℝ) (hr : ∀ i, 0 < r i)
    (hc : ∀ i, r i < (F i).center 2 ∧ (F i).center 2 < 1-r i)
    (sep : ∀ i j, i ≠ j → r i + r j ≤ dist (F i).center (F j).center)
    (small : ∀ i p, p ∈ (G.surface.coupon i).support → ‖coordinates p-(F i).center‖ ≤ r i/2)
    {δ : ℝ} (hδ : 0 < δ) (gap : ∀ i j, i ≠ j → δ ≤ |(F i).center 2 - (F j).center 2|) :
    ∃ (J : AmbientIsotopy) (hJ : J.Collared) (F' : Fin G.surface.coupons → CouponFrame),
      let H := J.mapColoredSurface G hJ
      Nonempty (ColoredMatching J G H) ∧
        (∀ i, (F' i).Realizes (H.surface.coupon i) ∧ (F' i).center = (F i).center ∧
          (F' i).top - (F' i).bottom < δ/3) ∧
        (∀ i j, (F i).center 2 < (F j).center 2 → (F' i).top < (F' j).bottom) ∧
        ∀ t p, (∀ i, r i ≤ ‖coordinates p-(F i).center‖) → J.forward (t,p) = p := by
  let ε i := min 1 (δ / (6 * ((F i).top-(F i).bottom)))
  have h i := sub_pos.mpr (F i).height_pos
  have hε i : ε i ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (div_pos hδ (mul_pos (by norm_num) (h i))), min_le_left ..⟩
  let F' i := (F i).contractedFrame (ε i) (hε i).1
  have center i : (F' i).center = (F i).center := contractedFrame_center ..
  have height i : (F' i).top - (F' i).bottom < δ/3 := by
    rw [show (F' i).top - (F' i).bottom = _ from contractedFrame_height ..]
    have bound := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) (h i))).mp
      (min_le_right 1 (δ / (6 * ((F i).top-(F i).bottom))))
    change ε i * (6 * ((F i).top-(F i).bottom)) ≤ δ at bound
    linarith only [bound,hδ]
  obtain ⟨J,hJ,inn,out⟩ := compose_contractions (fun i ↦ (F i).center) r ε hr hc hε sep Finset.univ
  refine ⟨J,hJ,F',⟨J.matching_mapColoredSurface G hJ⟩,fun i ↦
    ⟨realizes_contracted (hf i) (hε i).1 J _ (fun p hp ↦ inn i (Finset.mem_univ _) p (small i p hp)),
      center i,height i⟩, ?_, fun t p hp ↦ out t p (fun i _ ↦ hp i)⟩
  intro i j hij
  have g := gap i j (fun e ↦ hij.ne (congrArg (fun k ↦ (F k).center 2) e))
  rw [abs_of_neg (sub_neg.mpr hij), ← center i, ← center j] at g
  change δ ≤ -(((F' i).bottom + (F' i).top)/2 - ((F' j).bottom + (F' j).top)/2) at g
  linarith only [height i,height j,g,hδ]

end

end Turaev94.RibbonGraphs.CouponFrame
