/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistHalves
public import Turaev94.RibbonGraphs.Soundness.YangBaxterBlock
public import Turaev94.RibbonGraphs.JuxtaposedSurface

/-!
# The local spins are the juxtaposed bundle turns

Moving the rotation axis from the first slot to the midpoint of a block uses
a translation that vanishes at both free boundaries. Each recentered block
then fits strictly inside its boundary dividers throughout the rotation.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open CategoryTheory Set Twist RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

def midpoint (k : ℕ) : ℝ := offset k - 1

def shift (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) : Space :=
  let z := p.2.2
  let c := midpoint k
  (p.1 + τ * c * (1-cosine n z), p.2.1 - τ * c * sine n z,z)

private theorem undo (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) : shift k n (-τ) (shift k n τ p) = p := by
  rcases p with ⟨x,y,z⟩
  simp only [shift,Prod.mk.injEq,and_true]
  constructor <;> ring

private theorem shift_collar (k : ℕ) (n : ℤ) (τ : ℝ) (p : Space) (h : p.2.2 ≤ 1/4 ∨ 3/4 ≤ p.2.2) :
    shift k n τ p = p := by
  obtain ⟨hc,hs⟩ := boundary_angle n h
  simp [shift,hc,hs]

attribute [local fun_prop] smooth_sine smooth_cosine

def recenter (k : ℕ) (n : ℤ) : AmbientIsotopy where
  forward q := shift k n q.1 q.2
  backward q := shift k n (-q.1) q.2
  smooth := by unfold shift; fun_prop
  smooth_inv := by unfold shift; fun_prop
  left_inv τ _ p _ := by exact undo k n τ p
  right_inv τ _ p _ := by simpa only [neg_neg] using undo k n (-τ) p
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  start p _ := by simp [shift]
  fixed τ _ p h := by exact shift_collar k n τ p (h.imp (fun e ↦ by rw [e]; norm_num) (fun e ↦ by rw [e]; norm_num))

theorem recenter_collared (k : ℕ) (n : ℤ) : (recenter k n).Collared := by
  exact ⟨1/4,by norm_num,fun p h ↦ shift_collar k n 1 p (h.imp le_of_lt (fun e ↦ by linarith))⟩

def centered (n : ℤ) (s : List (SignedColor C)) :=
  (recenter s.length n).mapColoredSurface (CouponBelt.bundle n s).val (recenter_collared ..)

theorem centered_chart (n : ℤ) (s : List (SignedColor C)) (j : Fin s.length) {u z : ℝ} (hz : z ≤ 1) :
    ((centered n s).surface.band j).param (u,z) = atHeight z
      (midpoint s.length + phase (angle n z) * (((j.val+radius (u,z):ℝ):ℂ) - midpoint s.length)) := by
  change shift s.length n 1 (((CouponBelt.bundle n s).val.surface.band j).param (u,z)) = _
  rw [bundle_param n s j hz]
  simp only [shift,atHeight,Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,phase,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,sine,cosine,Prod.mk.injEq,and_true]
  constructor <;> ring

private theorem centered_bounds (n : ℤ) (s : List (SignedColor C)) (p : Space) (h : p ∈ (centered n s).surface.support) :
    1/2 < p.1 ∧ p.1 < s.length + 1/2 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin s.length, p ∈ ((centered n s).surface.band j).support := by
    have noA : IsEmpty (Fin (centered n s).surface.annuli) := Fin.isEmpty
    have noC : IsEmpty (Fin (centered n s).surface.coupons) := Fin.isEmpty
    change ∃ j : Fin (centered n s).surface.bands, _
    simpa only [RibbonPieces.support,iUnion_of_empty,union_empty,mem_iUnion] using h
  obtain ⟨⟨u,z⟩,hp,rfl⟩ := hj
  rw [centered_chart n s j hp.2.2]
  have jbound : (j.val:ℝ)+1 ≤ s.length := by exact_mod_cast j.isLt
  have hr : |radius (u,z)| ≤ 1/10 := by
    rw [abs_le]
    dsimp [radius]
    constructor <;> linarith [hp.1.1,hp.1.2]
  have dist : |j.val + radius (u,z) - midpoint s.length| ≤ (s.length : ℝ)/2-2/5 := by
    rw [abs_le] at *
    dsimp [midpoint,offset]
    constructor <;> linarith [hr.1,hr.2,show (0:ℝ) ≤ j.val by positivity]
  have bound := (abs_mul (Real.cos (angle n z)) (j.val + radius (u,z) - midpoint s.length)).trans_le
    ((mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using dist))
  simp only [atHeight,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,phase,
    Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,sub_self,mul_zero,sub_zero]
  have hh := abs_le.mp bound
  dsimp [midpoint,offset] at *
  constructor <;> linarith [hh.1,hh.2]

def placement (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) :
    LateralPlacement (centered n [a]).surface (centered n s).surface :=
  TriplePoint.Exchange.placement (fun p hp ↦ by exact (centered_bounds n [a] p hp).2) (fun p hp ↦ by exact (centered_bounds n s p hp).1)

theorem ambientIsotopic_localSpins (n : ℤ) (a : SignedColor C) (s : List (SignedColor C)) :
    AmbientIsotopic (placement n a s).coloredSurface (localSpins n a s).val := by
  let P := placement n a s
  have shift₁ : P.leftShift = fun _ ↦ 0 := rfl
  have shift₂ : P.rightShift = fun _ ↦ 1 := by change (fun _ : ℝ ↦ ((1:ℕ):ℝ)) = _; norm_num
  let e : Fin (1+s.length) ≃ Fin (s.length+1) := finCongr (Nat.add_comm 1 s.length)
  have en (j : Fin s.length) : e (Fin.natAdd 1 j) = j.succ := Fin.ext (Nat.add_comm 1 j.val)
  apply BraidStrips.ambientIsotopic_of_band_charts (G := P.coloredSurface) (H := (localSpins n a s).val)
    AmbientIsotopy.refl e rfl rfl rfl rfl
  · intro j
    induction j using Fin.addCases with
    | left j => change Fin 1 at j; obtain rfl := Subsingleton.elim j (0 : Fin 1); exact P.leftInclusion.band_color _
    | right j => erw [en]; exact P.rightInclusion.band_color j
  · intro j
    induction j using Fin.addCases with
    | left j => change Fin 1 at j; obtain rfl := Subsingleton.elim j (0 : Fin 1); exact P.leftInclusion.start _
    | right j => erw [en]; exact P.rightInclusion.start j
  · intro j p hp
    obtain ⟨u,z⟩ := p
    induction j using Fin.addCases with
    | left j =>
      change Fin 1 at j; obtain rfl := Subsingleton.elim j (0 : Fin 1)
      dsimp only [Function.comp_apply,AmbientIsotopy.endpoint,AmbientIsotopy.refl]
      erw [P.leftInclusion.band (0 : Fin 1) (u,z) hp,centered_chart n [a] _ hp.2.2]
      rw [shift₁]
      have zero : e (Fin.castAdd s.length (0 : Fin 1)) = 0 := rfl
      erw [zero]
      rw [localSpins_head n a s hp]
      simp [midpoint,offset,atHeight,lateralShift]
    | right j =>
      change (P.coloredSurface.surface.band _).param (u,z) = _
      erw [en]
      rw [P.rightInclusion.band j (u,z) hp,centered_chart n s j hp.2.2]
      rw [shift₂]
      rw [localSpins_tail n a s j hp]
      simp only [atHeight,lateralShift,midpoint,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Prod.mk.injEq,and_true]
      constructor <;> ring

theorem localSpins_model {n : ℤ} {a : SignedColor C} {s : List (SignedColor C)}
    {v : RibbonWord [a] [a]} {w : RibbonWord s s} (head : GeometricModel v (CouponBelt.bundle n [a]).val)
    (tail : GeometricModel w (CouponBelt.bundle n s).val) :
    GeometricModel (v.tensor w) (localSpins n a s).val := by
  have center (b : List (SignedColor C)) := (recenter b.length n).ambientIsotopic_mapColoredSurface
    (CouponBelt.bundle n b).val (recenter_collared ..)
  exact (GeometricModel.tensor (head.isotopy (center [a])) (tail.isotopy (center s))
    ⟨(placement n a s).juxtaposition⟩).isotopy (ambientIsotopic_localSpins n a s)

end Turaev94.RibbonGraphs.BundleTwist
