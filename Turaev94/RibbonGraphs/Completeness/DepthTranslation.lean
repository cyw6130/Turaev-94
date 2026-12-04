/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
import Mathlib.Tactic.FunProp

/-!
# Changing the depth of a standard lift

A smooth translation in depth depending on the picture point preserves all
projected curves and all overpass choices. Its collar condition fixes the
boundary planes throughout the motion. The results apply to bands, annuli
and coupons of any arity.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set StandardProjection
open scoped ContDiff

noncomputable section

/-- A depth displacement depending on picture coordinates, stationary near both free boundaries. -/
structure DepthTranslation where
  offset : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ offset
  collars : ∃ δ : ℝ, 0 < δ ∧ ∀ x z, z < δ ∨ 1-δ < z → offset (x,z) = 0

namespace DepthTranslation

variable (b : DepthTranslation)

def move (τ : ℝ) (p : Space) : Space := (p.1,p.2.1 + τ * b.offset (picture p),p.2.2)

theorem contDiff_move : ContDiff ℝ ∞ (fun q : ℝ × Space ↦ b.move q.1 q.2) := by
  have hs := b.smooth
  unfold move picture
  fun_prop

theorem move_inv (τ : ℝ) (p : Space) : b.move (-τ) (b.move τ p) = p := by
  rcases p with ⟨x,y,z⟩
  simp [move,picture]

/-- The ambient linear interpolation to the displaced lift. -/
def isotopy : AmbientIsotopy where
  forward q := b.move q.1 q.2
  backward q := b.move (-q.1) q.2
  smooth := b.contDiff_move
  smooth_inv := b.contDiff_move.comp (contDiff_fst.neg.prodMk contDiff_snd)
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  left_inv τ _ p _ := b.move_inv τ p
  right_inv τ _ p _ := by simpa only [neg_neg] using b.move_inv (-τ) p
  start p _ := by simp [move]
  fixed τ _ p hp := by
    obtain ⟨δ,hδ,h⟩ := b.collars
    have he : b.offset (picture p) = 0 :=
      h _ _ (hp.elim (fun h₀ ↦ Or.inl (h₀ ▸ hδ)) (fun h₁ ↦ Or.inr (by rw [h₁]; linarith)))
    simp [move,he]

theorem collared : b.isotopy.Collared := by
  obtain ⟨δ,hδ,h⟩ := b.collars
  exact ⟨δ,hδ,fun p hp ↦ by change b.move 1 p = p; simp [move,picture,h p.1 p.2.2 hp]⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- The lift obtained by translating the depth of the original colored patches. -/
def lift : ColoredRibbonSurface C s t := b.isotopy.mapColoredSurface G b.collared

theorem projectedCore (i : G.surface.Strand) :
    (b.lift G).surface.projectedCore i = G.surface.projectedCore i := by cases i <;> rfl

theorem coreDomain (i : G.surface.Strand) :
    (b.lift G).surface.coreDomain i = G.surface.coreDomain i := by cases i <;> rfl

/-- Preserve the component index, the angular seam convention and the real parameter. -/
def pointEquiv : G.surface.CorePoint ≃ (b.lift G).surface.CorePoint where
  toFun p := ⟨p.1,p.2.val, (b.coreDomain G p.1).symm ▸ p.2.property⟩
  invFun p := ⟨p.1,p.2.val, b.coreDomain G p.1 ▸ p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem location (p : G.surface.CorePoint) :
    (b.lift G).surface.location (b.pointEquiv G p) = G.surface.location p :=
  congrFun (b.projectedCore G p.1) p.2.val

theorem tangent (p : G.surface.CorePoint) :
    (b.lift G).surface.tangent (b.pointEquiv G p) = G.surface.tangent p :=
  congrArg (fun f : ℝ → ℝ × ℝ ↦ deriv f p.2.val) (b.projectedCore G p.1)

theorem heightFunction (i : G.surface.Strand) :
    (b.lift G).surface.heightFunction i = G.surface.heightFunction i :=
  funext fun z ↦ congrArg Prod.snd (congrFun (b.projectedCore G i) z)

theorem depthCoord (p : G.surface.CorePoint) : (b.lift G).surface.depthCoord (b.pointEquiv G p) =
    G.surface.depthCoord p + b.offset (G.surface.location p) := by
  obtain ⟨i | a,z⟩ := p <;> change _ + 1 * _ = _ <;> rw [one_mul] <;> rfl

theorem overcrossing (p q : G.surface.CorePoint) :
    (b.lift G).surface.Overcrossing (b.pointEquiv G p) (b.pointEquiv G q) ↔ G.surface.Overcrossing p q := by
  unfold RibbonSurface.Overcrossing
  erw [b.location G p,b.location G q,b.depthCoord G p,b.depthCoord G q]
  exact and_congr_right (fun he ↦ by rw [he,add_lt_add_iff_right])

theorem regularColor_eq (p : G.surface.CorePoint) (h hp) :
    regularColor (b.lift G) (b.pointEquiv G p) h = regularColor G p hp := by
  unfold regularColor
  erw [b.tangent G p]
  cases p with | mk i z => cases i <;> rfl

/-- The projected base intervals determine both abscissas and the two heights of a coupon. -/
theorem frame_coordinates (D : StandardProjection G) (E : StandardProjection (b.lift G))
    (q : Fin G.surface.coupons) :
    (E.frame q).left = (D.frame q).left ∧ (E.frame q).right = (D.frame q).right ∧
      (E.frame q).bottom = (D.frame q).bottom ∧ (E.frame q).top = (D.frame q).top := by
  have image (e : Base) : picture '' ((b.lift G).surface.coupon q).base e =
      picture '' (G.surface.coupon q).base e := by
    simp only [SmoothPatch.base,image_image]
    rfl
  have iff (e : Base) (x z : ℝ) :
      (x ∈ Icc (E.frame q).left (E.frame q).right ∧ z = (E.frame q).baseHeight e) ↔
      (x ∈ Icc (D.frame q).left (D.frame q).right ∧ z = (D.frame q).baseHeight e) := by
    have mem (F : CouponFrame) {P : Coupon} (h : F.Realizes P) :
        (x,z) ∈ picture '' P.base e ↔ x ∈ Icc F.left F.right ∧ z = F.baseHeight e := by
      rw [h.2 e]
      constructor
      · rintro ⟨p,⟨hp,_,hz⟩,he⟩
        have h₁ : p.1 = x := congrArg Prod.fst he
        exact ⟨h₁ ▸ hp,(congrArg Prod.snd he).symm.trans hz⟩
      · rintro ⟨hx,hz⟩; exact ⟨(x,F.depth,z),⟨hx,rfl,hz⟩,rfl⟩
    rw [← mem _ (E.flat q),← mem _ (D.flat q),image]
  have ends (F : CouponFrame) := F.width_pos.le
  have le₁ := (iff .bottom _ _).mp ⟨left_mem_Icc.mpr (ends _),rfl⟩
  have le₂ := (iff .bottom _ _).mpr ⟨left_mem_Icc.mpr (ends _),rfl⟩
  have hi₁ := (iff .top _ _).mp ⟨right_mem_Icc.mpr (ends _),rfl⟩
  have hi₂ := (iff .top _ _).mpr ⟨right_mem_Icc.mpr (ends _),rfl⟩
  exact ⟨le_antisymm le₂.1.1 le₁.1.1,le_antisymm hi₁.1.2 hi₂.1.2,le₁.2,hi₁.2⟩

end DepthTranslation

end

end Turaev94.RibbonGraphs
