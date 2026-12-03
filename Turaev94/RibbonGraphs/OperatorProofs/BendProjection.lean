/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.OperatorProofs.BendSurface

/-!
# The standard planar projection of the reparameterized bend

The projected horizontal coordinate of the new core is affine and injective. Its
height is a quadratic with exactly one nondegenerate extremum.
-/

@[expose] public section

namespace Turaev94.OperatorProofs.BendChart

open RibbonGraphs CategoryTheory Set Filter StandardProjection
open scoped Topology

noncomputable section

def depth (t : ℝ) := t*(1-t)

private theorem hasDerivAt_depth (t : ℝ) : HasDerivAt depth (1-2*t) t := by
  have h := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
  convert h using 1
  · rfl
  · change 1-2*t = 1*(1-t)+t*(-1)
    ring

def coreHeight (f z t : ℝ) := z - f*(1/2)*depth t

theorem coreHeight_derivative (f z t : ℝ) : HasDerivAt (coreHeight f z) (f*(t-1/2)) t := by
  have h := ((hasDerivAt_depth t).const_mul (f*(1/2))).const_sub z
  convert h using 1
  · rfl
  · ring

theorem coreHeight_second_deriv (f z t : ℝ) : deriv (deriv (coreHeight f z)) t = f := by
  rw [funext fun v ↦ (coreHeight_derivative f z v).deriv]
  simpa only [id_eq, mul_one] using (((hasDerivAt_id t).sub_const (1/2)).const_mul f).deriv

theorem coreHeight_sub_half (f z t : ℝ) :
    coreHeight f z t - coreHeight f z (1/2) = f/2 * (t-1/2)^2 := by
  unfold coreHeight depth
  ring

theorem isLocalMin_coreHeight_iff {f z t : ℝ} (hf : f ≠ 0) :
    IsLocalMin (coreHeight f z) t ↔ 0 < f ∧ t = 1/2 := by
  constructor
  · intro h
    have hc := (coreHeight_derivative f z t).deriv.symm.trans h.deriv_eq_zero
    obtain rfl : t = 1/2 := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hf)
    refine ⟨?_, rfl⟩
    have hle : ∀ᶠ v in 𝓝[>] (1/2:ℝ), coreHeight f z (1/2) ≤ coreHeight f z v :=
      (show ∀ᶠ v in 𝓝 (1/2:ℝ), _ from h).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,he⟩ := (eventually_mem_nhdsWithin.and hle).exists
    rw [← sub_nonneg, coreHeight_sub_half] at he
    exact (by nlinarith only [nonneg_of_mul_nonneg_left he (sq_pos_of_pos (sub_pos.mpr hv))] : 0 ≤ f).lt_of_ne hf.symm
  · rintro ⟨pos,rfl⟩
    exact Eventually.of_forall fun v ↦ sub_nonneg.mp ((coreHeight_sub_half f z v).symm ▸
      mul_nonneg (by linarith : 0 ≤ f/2) (sq_nonneg _))

theorem isLocalMax_coreHeight_iff {f z t : ℝ} (hf : f ≠ 0) :
    IsLocalMax (coreHeight f z) t ↔ f < 0 ∧ t = 1/2 := by
  have he : coreHeight (-f) (-z) = -(coreHeight f z) := by
    funext x
    change -z - -f*(1/2)*depth x = -(z-f*(1/2)*depth x)
    ring
  constructor
  · intro h
    have h' : IsLocalMin (coreHeight (-f) (-z)) t := he ▸ h.neg
    exact ((isLocalMin_coreHeight_iff (neg_ne_zero.mpr hf)).mp h').imp neg_pos.mp id
  · rintro ⟨hn,ht⟩
    have h' := (isLocalMin_coreHeight_iff (z := -z) (neg_ne_zero.mpr hf)).mpr ⟨neg_pos.mpr hn,ht⟩
    rw [he] at h'
    simpa only [Pi.neg_apply, neg_neg] using h'.neg

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {f z : ℝ} (chart : ∀ (i : Fin G.surface.bands) (v : ℝ),
  G.surface.projectedCore (.inl i) v = (3/2 + f*(1/2)*(2*v-1), coreHeight f z v))

include chart

theorem heightFunction_eq (i : Fin G.surface.bands) :
    G.surface.heightFunction (.inl i) = coreHeight f z :=
  funext fun v ↦ congrArg Prod.snd (chart i v)

theorem tangent_eq (i : Fin G.surface.bands) (v : {x : ℝ // x ∈ Icc 0 1}) :
    G.surface.tangent ⟨.inl i, v⟩ = (f, f*(v.val-1/2)) := by
  change deriv (G.surface.projectedCore (.inl i)) v.val = _
  rw [funext (chart i)]
  have hx : HasDerivAt (fun v : ℝ => 3/2+f*(1/2)*(2*v-1)) f v.val := by
    convert (((((hasDerivAt_id v.val).const_mul 2).sub_const 1).const_mul (f*(1/2))).const_add (3/2:ℝ)) using 1
    dsimp
    ring
  exact (HasDerivAt.prodMk hx (coreHeight_derivative f z v.val)).deriv

theorem location_injective (hf : f ≠ 0) (hb : G.surface.bands = 1) (ha : G.surface.annuli = 0) :
    Function.Injective G.surface.location := by
  rintro ⟨i|a,v⟩ ⟨j|b,w⟩ h
  · have hi : i = j := Fin.ext (by omega)
    subst j
    change G.surface.projectedCore (.inl i) v.val = G.surface.projectedCore (.inl i) w.val at h
    rw [chart,chart] at h
    have hx := congrArg Prod.fst h
    dsimp at hx
    obtain rfl : v = w := Subtype.ext (by apply mul_left_cancel₀ hf; linarith)
    rfl
  · exact Fin.elim0 (b.cast ha)
  · exact Fin.elim0 (a.cast ha)
  · exact Fin.elim0 (a.cast ha)

/-- The one-band planar diagram has no projected coincidences. -/
def projection (hf : f ≠ 0) (hb : G.surface.bands = 1) (ha : G.surface.annuli = 0)
    (hc : G.surface.coupons = 0) (bb : ∀ i, (G.surface.band i).IsBlackboard) : StandardProjection G where
  frame q := Fin.elim0 (q.cast hc)
  flat q := Fin.elim0 (q.cast hc)
  disjoint_frames q := Fin.elim0 (q.cast hc)
  band_blackboard := bb
  annulus_blackboard a := Fin.elim0 (a.cast ha)
  coupon_blackboard q := Fin.elim0 (q.cast hc)
  regular := by
    rintro ⟨i|a,v⟩
    · rw [tangent_eq chart i v]
      exact fun h => hf (congrArg Prod.fst h)
    · exact Fin.elim0 (a.cast ha)
  separated_depth p q hp h := (hp (location_injective chart hf hb ha h)).elim
  double_points p q _ h := (lt_irrefl _ ((location_injective chart hf hb ha h.1) ▸ h.2)).elim
  transverse p q h := (lt_irrefl _ ((location_injective chart hf hb ha h.1) ▸ h.2)).elim
  interior_crossings p q h := (lt_irrefl _ ((location_injective chart hf hb ha h.1) ▸ h.2)).elim
  coupon_contacts _ q := Fin.elim0 (q.cast hc)

end

end Turaev94.OperatorProofs.BendChart
