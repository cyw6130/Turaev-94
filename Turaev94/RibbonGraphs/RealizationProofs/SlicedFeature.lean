/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedGeneric

/-!
# Reading a local feature after lateral transport

At an extremum the vertical velocity vanishes, so the shear fixes the horizontal
tangent. At a crossing it adds the same number to the two slopes. The ordered
coupon bases and the coupon morphism are carried by the lateral inclusion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection RibbonSurface
open scoped ContDiff

theorem RibbonSurface.heightFunction_deriv_eq_tangent_snd (G : RibbonSurface k l) (p : G.CorePoint) :
    deriv (G.heightFunction p.1) p.2.val = (G.tangent p).2 :=
  HasDerivAt.deriv (((G.smooth_projectedCore p.1).differentiable (by decide) p.2.val).hasDerivAt.snd)

namespace LateralInclusion

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {J : ColoredRibbonSurface C u v}
    {a : ℝ → ℝ} {i j k} (I : LateralInclusion G J a i j k)
    (ha : ContDiff ℝ ∞ a) (ht : SameCoreHeights i j)

def mapFeature : LocalFeature G → LocalFeature J
  | .minimum x h => .minimum _ ((I.event_occurs_iff ht (.minimum x)).mpr h)
  | .maximum x h => .maximum _ ((I.event_occurs_iff ht (.maximum x)).mpr h)
  | .coupon q => .coupon (k q)
  | .crossing x y h hx hy => .crossing _ _ ((I.overcrossing_iff x y).mpr h)
      (by rw [I.tangent ha]; exact hx) (by rw [I.tangent ha]; exact hy)

theorem mapFeature_event (F : LocalFeature G) :
    (I.mapFeature ha ht F).event = mapDiagramEvent i j k F.event := by cases F <;> rfl

include I in
theorem direction_eq (p : G.surface.CorePoint) :
    J.surface.direction (mapCorePoint i j p).1 = G.surface.direction p.1 := by
  obtain ⟨b|b,t⟩ := p
  · change (if (J.surface.band (i b)).start = .bottom then _ else _) = _
    rw [I.start]; rfl
  · change (if (J.surface.annulus (j b)).increasing then _ else _) = _
    rw [I.direction]; rfl

include I in
theorem strandColor_eq (p : G.surface.CorePoint) :
    StandardProjection.strandColor J (mapCorePoint i j p).1 = StandardProjection.strandColor G p.1 := by
  obtain ⟨b|b,t⟩ := p
  · exact I.band_color b
  · exact I.annulus_color b

theorem _root_.Turaev94.RibbonGraphs.StandardProjection.LocalFeature.coupon_read_eq {a b c d : List (SignedColor C)}
    (f : boundaryObject a ⟶ boundaryObject b) (g : boundaryObject c ⟶ boundaryObject d)
    (h : a = c) (h' : b = d) (he : HEq f g) :
    (⟨a,b,RibbonWord.ofGenerator (.coupon f)⟩ : (l : List (SignedColor C)) × (r : List (SignedColor C)) × RibbonWord l r)
      = ⟨c,d,.ofGenerator (.coupon g)⟩ := by
  subst c d
  cases eq_of_heq he
  rfl

theorem mapFeature_read (F : LocalFeature G) : (I.mapFeature ha ht F).read = F.read := by
  cases F with
  | minimum x h | maximum x h =>
    have hz := h.2.deriv_eq_zero
    rw [G.surface.heightFunction_deriv_eq_tangent_snd x] at hz
    simp only [mapFeature,LocalFeature.read,I.direction_eq,I.tangent ha,hz,mul_zero,add_zero]
    erw [I.strandColor_eq x]
  | coupon q =>
    exact LocalFeature.coupon_read_eq _ _ (I.boundary q .bottom).symm (I.boundary q .top).symm (I.color q).symm
  | crossing x y h hx hy =>
    have hxy := congrArg Prod.snd h.1
    have shift (p : G.surface.CorePoint) (hp : (G.surface.tangent p).2 ≠ 0) :
        (J.surface.tangent (mapCorePoint i j p)).1 / (J.surface.tangent (mapCorePoint i j p)).2 =
        (G.surface.tangent p).1 / (G.surface.tangent p).2 + deriv a (G.surface.location p).2 := by
      rw [I.tangent ha]
      dsimp
      field_simp
    dsimp only [mapFeature,LocalFeature.read]
    erw [I.regularColor_eq ha x hx,I.regularColor_eq ha y hy]
    simp only [shift x hx,shift y hy,hxy,add_lt_add_iff_right]

end

end LateralInclusion

end Turaev94.RibbonGraphs
