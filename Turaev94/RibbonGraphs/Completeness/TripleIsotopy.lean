/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.TriplePoint
public import Turaev94.RibbonGraphs.RealizationProofs.PlacementIsotopy
public import Turaev94.RibbonGraphs.RealizationProofs.OrientedTransport
import Mathlib.Tactic.FinCases

/-!
# An ambient isotopy through a projected triple point

A horizontal shear vanishes on the front and rear ribbons. On the middle
ribbon its displacement carries the entire rectangular chart from one
resolution to the other. The shear fixes the boundary planes pointwise.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open Set CategoryTheory
open scoped ContDiff

noncomputable section

/-- Horizontal velocity at depth `y` and height `z`, zero along both outside bands. -/
def speed (m n : ℝ) (yz : ℝ × ℝ) :=
  (n-m) * width yz.2 * (width yz.2 ^ 2 - yz.1 ^ 2)

theorem contDiff_speed (m n : ℝ) : ContDiff ℝ ∞ (speed m n) := by
  have hw : ContDiff ℝ ∞ (fun yz : ℝ × ℝ ↦ width yz.2) := contDiff_width.comp contDiff_snd
  exact (contDiff_const.mul hw).mul ((hw.pow _).sub (contDiff_fst.pow _))

/-- Move the middle ribbon horizontally through the projected double point. -/
def isotopy (m n : ℝ) : AmbientIsotopy :=
  LateralPlacement.shearIsotopy 0 (speed m n) contDiff_const (contDiff_speed m n)
    (fun _ ↦ by simp [speed, (bottom (z := 0) (by norm_num)).1])
    (fun _ ↦ by simp [speed, (top (z := 1) (by norm_num)).1])

theorem forward_apply (m n τ : ℝ) (p : Space) :
    (isotopy m n).forward (τ,p) = (p.1 + τ * speed m n p.2,p.2) := by
  simp [isotopy, LateralPlacement.shearIsotopy, LateralPlacement.depthShift,
    LateralPlacement.across]

/-- Every point of every band follows the model with linearly varying parameter. -/
theorem forward_chart (m n τ : ℝ) (i : Fin 3) (p : ℝ × ℝ) :
    (isotopy m n).forward (τ,shiftedParam i (horizontal m i) (depth i) p) =
      shiftedParam i (horizontal (m+τ*(n-m)) i) (depth i) p := by
  obtain ⟨u,z⟩ := p
  rw [forward_apply, shiftedParam_apply, shiftedParam_apply]
  refine Prod.ext ?_ rfl
  fin_cases i <;> norm_num [speed, depth, horizontal]; ring

theorem endpoint_chart (m n : ℝ) (i : Fin 3) (p : ℝ × ℝ) :
    (isotopy m n).endpoint (shiftedParam i (horizontal m i) (depth i) p) =
      shiftedParam i (horizontal n i) (depth i) p := by
  simpa only [AmbientIsotopy.endpoint, one_mul, add_sub_cancel] using forward_chart m n 1 i p

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- A colored matching on the actual smooth surfaces, for all core directions. -/
def matching (m n : ℝ) (a b c : SignedColor C) :
    ColoredMatching (isotopy m n) (tangle m a b c).val (tangle n a b c).val := by
  let G := (tangle m a b c).val.surface
  let H := (tangle n a b c).val.surface
  have chart (i : Fin 3) : EqOn ((isotopy m n).endpoint ∘ (G.band i).param)
      (H.band i).param unitSquare := fun p _ ↦ endpoint_chart m n i p
  refine {
    bands := Equiv.refl _
    band_color := fun _ ↦ rfl
    band_surface := fun i ↦ (isotopy m n).image_orientedSupport ?_ (chart i)
    band_bases := fun i ↦ ⟨Equiv.refl _, rfl,
      fun e ↦ SmoothPatch.image_base_of_endpoint (chart i) e⟩
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    annulus_color := fun a ↦ a.elim0
    annulus_surface := fun a ↦ a.elim0
    annulus_direction := fun a ↦ a.elim0
    coupon_surface := fun q ↦ q.elim0
    coupon_bases := fun q ↦ q.elim0
    coupon_attachments := fun q ↦ q.elim0
    coupon_boundary := fun q ↦ q.elim0
    coupon_color := fun q ↦ q.elim0 }
  exact fun p hp ↦ G.in_slab p (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,hp⟩)))

theorem isotopyClass_eq (m n : ℝ) (a b c : SignedColor C) :
    (tangle m a b c).val.isotopyClass = (tangle n a b c).val.isotopyClass :=
  AmbientIsotopic.isotopyClass_eq ⟨isotopy m n, ⟨matching m n a b c⟩⟩

end

end Turaev94.RibbonGraphs.TriplePoint
