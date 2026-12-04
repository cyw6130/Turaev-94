/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponJets
public import Turaev94.RibbonGraphs.Completeness.CouponBall

/-!
# Interior moving balls for the coupon jets

Each coupon center travels in the open slab. Compactness gives a uniform
positive radius for pairwise disjoint moving balls. A single positive
dilation places all stages of all the radial chart deformations in their
respective inner balls.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set
open scoped ContDiff

noncomputable section

private theorem finite_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ a > 0, ∀ i, a ≤ f i := by
  obtain ⟨a, ha, h⟩ := (Set.finite_range f).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := 0) (by rintro _ ⟨i, rfl⟩; exact hf i)
  exact ⟨a, ha, fun i ↦ h _ ⟨i, rfl⟩⟩

/-- A slab diffeomorphism fixing both boundary planes preserves the open slab. -/
theorem _root_.Turaev94.RibbonGraphs.AmbientIsotopy.height_mem_Ioo (I : AmbientIsotopy) {t : ℝ} (ht : t ∈ Icc 0 1)
    {p : Space} (hp : p.2.2 ∈ Ioo 0 1) : (I.forward (t,p)).2.2 ∈ Ioo 0 1 := by
  let z := I.forward (t,p)
  have hs : p ∈ slab := ⟨hp.1.le, hp.2.le⟩
  have hz : z ∈ slab := I.maps_slab t ht hs
  have off (e : z.2.2 = 0 ∨ z.2.2 = 1) : False := by
    have eq := (I.left_inv t ht p hs).symm.trans (I.symm.fixed t ht z e)
    rw [← eq] at e
    exact e.elim hp.1.ne' hp.2.ne
  exact ⟨lt_of_le_of_ne hz.1 (fun e ↦ off (.inl e.symm)), lt_of_le_of_ne hz.2 (fun e ↦ off (.inr e))⟩

/-- A common radius and dilation for every jet in the deformation of every moving
coupon. The centers and distances are in the Euclidean coordinates of the local
ambient rotations. The conclusion also covers surfaces with zero or one coupon. -/
theorem exists_localized_coupon_jets (I : AmbientIsotopy) (G : RibbonSurface k l) :
    let F (i : Fin G.coupons) (q : ℝ × (ℝ × ℝ)) := I.forward (q.1, (G.coupon i).param q.2)
    let c (i : Fin G.coupons) (t : ℝ) := coordinates (F i (t, Coupon.chartCenter))
    ∃ r > 0, ∃ ε ∈ Ioc (0 : ℝ) 1,
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → c i t 2 ∈ Icc r (1-r)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → r+r < dist (c i t) (c j t)) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare,
        ‖ε • (coordinates (Coupon.rescaledChart (F i) t a p) - c i t)‖ ≤ r/2 := by
  intro F c
  let p (i : Fin G.coupons) := (G.coupon i).param Coupon.chartCenter
  have mem (i) : p i ∈ (G.coupon i).support := ⟨_, Coupon.chartCenter_mem_unitSquare, rfl⟩
  have hc (i) : Continuous (c i) := by
    change Continuous (fun t : ℝ ↦ coordinates (I.forward (t,p i)))
    exact contDiff_coordinates.continuous.comp (I.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have cz (i) : Continuous (fun t ↦ c i t 2) := (EuclideanSpace.proj 2).continuous.comp (hc i)
  have zpos (i t) (ht : t ∈ Icc (0 : ℝ) 1) : c i t 2 ∈ Ioo (0 : ℝ) 1 :=
    I.height_mem_Ioo ht (G.coupon_interior i (mem i))
  have wall (i) := isCompact_Icc.exists_forall_le'
    ((cz i).min (continuous_const.sub (cz i))).continuousOn (a := (0 : ℝ))
    (fun t ht ↦ lt_min (zpos i t ht).1 (sub_pos.mpr (zpos i t ht).2))
  choose d dp hd using wall
  obtain ⟨D, hD, walls⟩ := finite_lower d dp
  let Pair := {ij : Fin G.coupons × Fin G.coupons // ij.1 ≠ ij.2}
  have sep (ij : Pair) : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      δ ≤ dist (c ij.val.1 t) (c ij.val.2 t) := by
    obtain ⟨⟨i,j⟩, hij⟩ := ij
    apply isCompact_Icc.exists_forall_le' ((hc i).dist (hc j)).continuousOn
    intro t ht
    apply dist_pos.mpr
    intro same
    have eq : I.forward (t,p i) = I.forward (t,p j) :=
      (ambientPoint_coordinates _).symm.trans ((congrArg ambientPoint same).trans (ambientPoint_coordinates _))
    have slabp (u) : p u ∈ slab := G.in_slab _ (.inr (mem_iUnion.mpr ⟨u, mem u⟩))
    have eqp := (I.left_inv t ht _ (slabp i)).symm.trans
      ((congrArg (fun x ↦ I.backward (t,x)) eq).trans (I.left_inv t ht _ (slabp j)))
    exact Set.disjoint_left.mp (G.disjoint_coupons hij) (eqp ▸ mem i) (mem j)
  choose δ pos hsep using sep
  obtain ⟨Δ, hΔ, dist_le⟩ := finite_lower δ pos
  let r := min D (Δ / 3)
  have hr : 0 < r := lt_min hD (by positivity)
  let K := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ unitSquare)
  have compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let size (i : Fin G.coupons) (q : ℝ × ℝ × ℝ × ℝ) :=
    ‖coordinates (Coupon.rescaledChart (F i) q.1 q.2.1 q.2.2) - c i q.1‖
  have bounded (i) : ∃ B : ℝ, ∀ q ∈ K, size i q ≤ B := by
    have hf : ContDiff ℝ ∞ (F i) := I.smooth.comp (contDiff_fst.prodMk ((G.coupon i).smooth.comp contDiff_snd))
    have hs : Continuous (size i) := ((contDiff_coordinates.continuous.comp
      (Coupon.contDiff_rescaledChart hf).continuous).sub ((hc i).comp continuous_fst)).norm
    obtain ⟨B, h⟩ := compact.bddAbove_image hs.continuousOn
    exact ⟨B, fun q hq ↦ h ⟨q, hq, rfl⟩⟩
  choose B hB using bounded
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  let b := max 1 M
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  let ε := min 1 (r / (2*b))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hr (by positivity))
  refine ⟨r, hr, ε, ⟨hε, min_le_left ..⟩, ?_, ?_, ?_⟩
  · intro i t ht
    have h := (min_le_left D (Δ/3)).trans ((walls i).trans (hd i t ht))
    have hi : r ≤ 1 - c i t 2 := h.trans (min_le_right ..)
    exact ⟨h.trans (min_le_left ..), by linarith only [hi]⟩
  · intro t ht i j hij
    let ij : Pair := ⟨(i,j), hij⟩
    have h := (dist_le ij).trans (hsep ij t ht)
    have h' : r ≤ Δ/3 := min_le_right ..
    linarith only [h', h, hΔ]
  · intro i t ht a ha x hx
    have bound : size i (t,a,x) ≤ b :=
      (hB i _ ⟨ht,ha,hx⟩).trans ((hM ⟨i,rfl⟩).trans (le_max_right ..))
    have small : ε * (2*b) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right 1 _)
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    change ε * size i (t,a,x) ≤ r/2
    linarith only [mul_le_mul_of_nonneg_left bound hε.le, small]

end

end Turaev94.RibbonGraphs.CouponFrame
