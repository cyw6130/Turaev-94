/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelIsotopy
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Projected cores of the two coupon slide drawings

The passing core is a graph over the full height interval. Each tooth of
the comb is parametrized by normalized height in the bottom or top third.
These coordinates keep both the crossing parameter and its signed color.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open CategoryTheory Set StandardProjection ElementaryCoupon

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (a : SignedColor C) {s t : List (SignedColor C)} (early : Bool) (sign : CrossingSign)
variable (f : boundaryObject s ⟶ boundaryObject t)


def point (j : BandIndex s.length t.length) (u : Icc (0:ℝ) 1) : (coloredSurface a s t early sign f).surface.CorePoint :=
  ⟨.inl ((bandIndex _ _).symm j), u⟩

theorem exists_point (p : (coloredSurface a s t early sign f).surface.CorePoint) :
    ∃ j u, p = point a early sign f j u := by
  obtain ⟨b|j,u⟩ := p
  · exact ⟨bandIndex _ _ b,u, by
      exact congrArg (fun b : Fin (s.length+t.length+1) ↦ (⟨.inl b,u⟩ : (coloredSurface a s t early sign f).surface.CorePoint))
        ((bandIndex _ _).symm_apply_apply b).symm⟩
  · exact j.elim0

theorem point_inj {i j : BandIndex s.length t.length} {u v : Icc (0:ℝ) 1} :
    point a early sign f i u = point a early sign f j v ↔ i = j ∧ u = v := by
  constructor
  · intro h
    have hb := Sum.inl.inj (congrArg Sigma.fst h)
    obtain rfl := (bandIndex _ _).symm.injective hb
    exact ⟨rfl,Subtype.ext (congrArg (fun p : (coloredSurface a s t early sign f).surface.CorePoint ↦ p.2.val) h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Centerline before applying the picture projection. -/
def center (k l : ℕ) (early : Bool) (sign : CrossingSign) : BandIndex k l → ℝ → Space
  | none, u => (1 + passOffset k l early u, depth sign u, u)
  | some (.inl i), u => (i.val+2, 0, u/3)
  | some (.inr j), u => (j.val+1, 0, 2/3+u/3)

theorem coreCurve_eq (j : BandIndex s.length t.length) (u : ℝ) :
    (coloredSurface a s t early sign f).surface.coreCurve (.inl ((bandIndex _ _).symm j)) u = center _ _ early sign j u := by
  change (chart early sign _ ((bandIndex _ _) ((bandIndex _ _).symm j))).param (1/2,u) = _
  rw [Equiv.apply_symm_apply]
  rcases j with _ | (i|j)
  · rw [show (chart early sign _ none).param (1/2,u) = shiftedParam (0 : Fin 1) _ _ (1/2,u) from rfl,
      shiftedParam_apply]
    norm_num [center]
  · change (bandBox i.succ .bottom).point (1/2,u) = _
    rw [FlatBox.point_apply]
    simp only [bandBox, center, Fin.val_succ, Nat.cast_add, Nat.cast_one, sub_zero, zero_add, Prod.mk.injEq]
    exact ⟨by ring, trivial, by ring⟩
  · change (bandBox j .top).point (1/2,u) = _
    rw [FlatBox.point_apply]
    simp only [bandBox, center, Prod.mk.injEq]
    exact ⟨by ring,trivial,by ring⟩

theorem location_point (j : BandIndex s.length t.length) (u : Icc (0:ℝ) 1) :
    (coloredSurface a s t early sign f).surface.location (point a early sign f j u) = picture (center _ _ early sign j u) :=
  congrArg picture (coreCurve_eq a early sign f j u)

theorem depth_point (j : BandIndex s.length t.length) (u : Icc (0:ℝ) 1) :
    (coloredSurface a s t early sign f).surface.depthCoord (point a early sign f j u) = (center _ _ early sign j u).2.1 :=
  congrArg (fun x : Space ↦ x.2.1) (coreCurve_eq a early sign f j u)

def centerVelocity (k l : ℕ) (early : Bool) : BandIndex k l → ℝ → ℝ × ℝ
  | none, u => (deriv (passOffset k l early) u,1)
  | some _, _ => (0,1/3)

private theorem derivative (j : BandIndex s.length t.length) (u : ℝ) :
    HasDerivAt ((coloredSurface a s t early sign f).surface.projectedCore (.inl ((bandIndex _ _).symm j)))
      (centerVelocity _ _ early j u) u := by
  rw [show (coloredSurface a s t early sign f).surface.projectedCore (.inl ((bandIndex _ _).symm j)) =
    (fun z ↦ picture (center _ _ early sign j z)) from funext (fun z ↦ congrArg picture (coreCurve_eq a early sign f j z))]
  rcases j with _ | (i|i)
  · exact (((contDiff_passOffset _ _ early).differentiable (by decide) u).hasDerivAt.const_add 1).prodMk (hasDerivAt_id u)
  · exact (hasDerivAt_const u _).prodMk ((hasDerivAt_id u).div_const 3)
  · exact (hasDerivAt_const u _).prodMk (((hasDerivAt_id u).div_const 3).const_add (2/3))

theorem tangent_point (j : BandIndex s.length t.length) (u : Icc (0:ℝ) 1) :
    (coloredSurface a s t early sign f).surface.tangent (point a early sign f j u) = centerVelocity _ _ early j u :=
  (derivative a early sign f j u).deriv

theorem tangent_height_pos (p : (coloredSurface a s t early sign f).surface.CorePoint) : 0 < ((coloredSurface a s t early sign f).surface.tangent p).2 := by
  obtain ⟨j,u,rfl⟩ := exists_point a early sign f p
  rw [tangent_point]
  cases j <;> norm_num [centerVelocity]

theorem height_deriv_ne (p : (coloredSurface a s t early sign f).surface.CorePoint) :
    deriv ((coloredSurface a s t early sign f).surface.heightFunction p.1) p.2.val ≠ 0 := by
  rw [(coloredSurface a s t early sign f).surface.deriv_heightFunction]
  exact (tangent_height_pos a early sign f p).ne'

theorem regularColor_point (j : BandIndex s.length t.length) (u : Icc (0:ℝ) 1) (hr) :
    regularColor (coloredSurface a s t early sign f) (point a early sign f j u) hr = colorAt a s t j := by
  have hd : (coloredSurface a s t early sign f).surface.direction (point a early sign f j u).1 =
      if strandStart (colorAt a s t j) = .bottom then 1 else -1 := by
    change (if (chart early sign _ ((bandIndex _ _) ((bandIndex _ _).symm j))).start = .bottom then _ else _) = _
    rw [Equiv.apply_symm_apply]
    cases j <;> rfl
  have hc : StandardProjection.strandColor (coloredSurface a s t early sign f) (point a early sign f j u).1 = RibbonGraphs.strandColor (colorAt a s t j) :=
    congrArg (RibbonGraphs.strandColor ∘ colorAt a s t) ((bandIndex _ _).apply_symm_apply j)
  have hz := tangent_height_pos a early sign f (point a early sign f j u)
  unfold regularColor
  rw [hd,hc]
  cases colorAt a s t j <;> simp [RibbonGraphs.strandColor, strandStart, hz, hz.not_gt]

end Turaev94.RibbonGraphs.CouponSlide
