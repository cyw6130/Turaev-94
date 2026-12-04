/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistMotion
public import Turaev94.RibbonGraphs.Soundness.GeneralCouponBelt

/-!
# The product cut between local spins and the orbital braid

At the common face, both lifted angles have completed an integer number of
turns. Cutting there factors the rigid bundle arrow as the stack of the
two explicit colored tangles.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set CategoryTheory HeightStrip Twist
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (n : ℤ) (a : SignedColor C) (s : List (SignedColor C))

theorem phase_angle_boundary {z : ℝ} (h : z ≤ 1/4 ∨ 3/4 ≤ z) : phase (angle n z) = 1 := by
  obtain ⟨h₁,h₂⟩ := boundary_angle n h
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re _).trans h₁
  · exact (Complex.exp_ofReal_mul_I_im _).trans h₂

theorem separated_height (j : Fin (s.length+1)) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
    (((separated n a s).surface.band j).param p).2.2 = p.2 := by
  obtain ⟨u,z⟩ := p
  induction j using Fin.cases with
  | zero => exact congrArg (fun p : Space ↦ p.2.2) (head_chart n a s hp)
  | succ j => exact congrArg (fun p : Space ↦ p.2.2) (tail_chart n a s j hp)

private theorem collar_chart (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1)
    (h₁ : phase (angle n (2*z)) = 1) (h₂ : phase (angle n (2*z-1)) = 1)
    (i : Fin (s.length+1)) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (((separated n a s).surface.band i).param (u,z)) = rectangleParam i (u,z) := by
  induction i using Fin.cases with
  | zero =>
    rw [head_chart n a s ⟨hu,hz⟩,h₁,one_mul,rectangleParam_apply]
    simp [atHeight,radius]
    ring
  | succ j =>
    rw [tail_chart n a s j ⟨hu,hz⟩,h₁,h₂,one_mul,one_mul,add_sub_cancel,rectangleParam_apply]
    simp [atHeight,radius]
    ring

def cut (c : ℝ) (hc : c = 0 ∨ c = 1/2 ∨ c = 1) :
    ColoredCut (separated n a s) c (a::s) where
  slot := Equiv.refl _
  color i := by
    change (if strandStart (a::s)[i] = .top then .down (strandColor (a::s)[i]) else .up (strandColor (a::s)[i])) = (a::s)[i]
    cases (a::s)[i] <;> rfl
  collar := by
    have bounds : ∀ᶠ z in 𝓝 c,
        (2*z ≤ 1/4 ∨ 3/4 ≤ 2*z) ∧ (2*z-1 ≤ 1/4 ∨ 3/4 ≤ 2*z-1) := by
      filter_upwards [Ioo_mem_nhds (show c-1/8 < c by linarith) (show c < c+1/8 by linarith)] with z hz
      rcases hc with rfl|rfl|rfl
      · exact ⟨.inl (by linarith [hz.2]),.inl (by linarith [hz.2])⟩
      · exact ⟨.inr (by linarith [hz.1]),.inl (by linarith [hz.2])⟩
      · exact ⟨.inr (by linarith [hz.1]),.inr (by linarith [hz.1])⟩
    filter_upwards [bounds.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hb hz
    exact fun j u hu ↦ collar_chart n a s z hz (phase_angle_boundary n hb.1) (phase_angle_boundary n hb.2) j hu

/-- The local spin factor on the head and the tail. -/
def localSpins : ColoredRibbonTangle C (a::s) (a::s) :=
  betweenCuts (separated n a s) (separated_height n a s) (half .bottom)
    (cut n a s 0 (.inl rfl)) (cut n a s (1/2) (.inr (.inl rfl)))

/-- The upper factor moves the tail around the head with horizontal widths. -/
def orbit : ColoredRibbonTangle C (a::s) (a::s) :=
  betweenCuts (separated n a s) (separated_height n a s) (half .top)
    (cut n a s (1/2) (.inr (.inl rfl))) (cut n a s 1 (.inr (.inr rfl)))

theorem bundleArrow_eq_localSpins_comp_orbit (M : RibbonGraphCategoryData C) :
    letI := M.category
    CouponBelt.bundleArrow M n (a::s) =
      cast (M.same _ _).symm (localSpins n a s).val.isotopyClass ≫ cast (M.same _ _).symm (orbit n a s).val.isotopyClass := by
  refine (congrArg (cast (M.same _ _).symm) (ambientIsotopic_separated n a s).isotopyClass_eq).trans ?_
  exact (M.stack (localSpins n a s).val (orbit n a s).val).2 _ ⟨stackedHalves (separated n a s)
    (separated_height n a s) (cut n a s 0 (.inl rfl)) (cut n a s (1/2) (.inr (.inl rfl)))
    (cut n a s 1 (.inr (.inr rfl))) rfl rfl⟩

private theorem rescale (S : HeightStrip) (w : ℂ) (z : ℝ) :
    S.normalize (atHeight (S.height z) w) = atHeight z w :=
  Prod.ext rfl (Prod.ext rfl (S.unitHeight_height z))

theorem localSpins_head {u z : ℝ} (hp : (u,z) ∈ unitSquare) :
    (((localSpins n a s).val.surface.band (0 : Fin (s.length+1))).param (u,z)) =
      atHeight z (phase (angle n z) * (radius (u,z) : ℂ)) := by
  let S := half .bottom
  change S.normalize (((separated n a s).surface.band (0 : Fin (s.length+1))).param (u,S.height z)) = _
  rw [head_chart n a s (u := u) (z := S.height z) ⟨hp.1,S.height_mem_unit hp.2⟩,rescale]
  have hh : 2*S.height z = z := by dsimp [S,half,height]; ring
  rw [hh]
  rfl

theorem localSpins_tail (j : Fin s.length) {u z : ℝ} (hp : (u,z) ∈ unitSquare) :
    (((localSpins n a s).val.surface.band j.succ).param (u,z)) = atHeight z
      (offset s.length + phase (angle n z) * (((j.val+1+radius (u,z):ℝ):ℂ) - offset s.length)) := by
  let S := half .bottom
  change S.normalize (((separated n a s).surface.band j.succ).param (u,S.height z)) = _
  rw [tail_chart n a s j (u := u) (z := S.height z) ⟨hp.1,S.height_mem_unit hp.2⟩,rescale]
  have hh : 2*S.height z = z := by dsimp [S,half,height]; ring
  rw [hh,phase_angle_boundary n (.inl (by linarith [hp.2.2])),one_mul]
  rfl

theorem orbit_head {u z : ℝ} (hp : (u,z) ∈ unitSquare) :
    (((orbit n a s).val.surface.band (0 : Fin (s.length+1))).param (u,z)) = atHeight z (radius (u,z) : ℂ) := by
  let S := half .top
  change S.normalize (((separated n a s).surface.band (0 : Fin (s.length+1))).param (u,S.height z)) = _
  rw [head_chart n a s (u := u) (z := S.height z) ⟨hp.1,S.height_mem_unit hp.2⟩,rescale,phase_angle_boundary n (.inr ?_),one_mul]
  · rfl
  · dsimp [S,half,height]; linarith [hp.2.1]

theorem orbit_tail (j : Fin s.length) {u z : ℝ} (hp : (u,z) ∈ unitSquare) :
    (((orbit n a s).val.surface.band j.succ).param (u,z)) = atHeight z
      (phase (angle n z) * offset s.length + (((j.val+1+radius (u,z):ℝ):ℂ) - offset s.length)) := by
  let S := half .top
  change S.normalize (((separated n a s).surface.band j.succ).param (u,S.height z)) = _
  rw [tail_chart n a s j (u := u) (z := S.height z) ⟨hp.1,S.height_mem_unit hp.2⟩,rescale]
  have hh : 2*S.height z-1 = z := by dsimp [S,half,height]; ring
  rw [hh,phase_angle_boundary n (z := 2*S.height z) (.inr ?_),one_mul]
  · rfl
  · dsimp [S,half,height]; linarith [hp.2.1]

end Turaev94.RibbonGraphs.BundleTwist
