/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.AffineLayers

/-!
# Decorated transport in each layer of a triple stack

One ambient height isotopy carries all three layers to their new affine
placements. In the coordinates of each input graph its only effect is a
reparametrization of a sufficiently short top collar.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t u : List (SignedColor C)}

/-- The layer motion and its action on the original decorated graph. -/
structure RebracketedLayer (I : AmbientIsotopy) (G : ColoredRibbonSurface C r s) (a b : AffineLayer) where
  motion : AmbientIsotopy
  points : I.endpoint ∘ a.point = b.point ∘ motion.endpoint
  tangents : I.tangentEndpoint ∘ a.tangent = b.tangent ∘ motion.tangentEndpoint
  orientation : ∀ V, motion.tangentEndpoint '' G.orientedRibbons V = G.orientedRibbons V
  sides : motion.endpoint '' G.surface.ribbonSides = G.surface.ribbonSides
  coupons : ∀ i, CouponTransport G G i i motion.endpoint motion.tangentEndpoint

variable {I : AmbientIsotopy} {G : ColoredRibbonSurface C r s} {a b : AffineLayer}

theorem RebracketedLayer.image_oriented (P : RebracketedLayer I G a b) (V : C) :
    I.tangentEndpoint '' (a.tangent '' G.orientedRibbons V) = b.tangent '' G.orientedRibbons V := by
  rw [← image_comp,P.tangents,image_comp,P.orientation]

theorem RebracketedLayer.image_sides (P : RebracketedLayer I G a b) :
    I.endpoint '' (a.point '' G.surface.ribbonSides) = b.point '' G.surface.ribbonSides := by
  rw [← image_comp,P.points,image_comp,P.sides]

theorem RebracketedLayer.compare_coupon {X Y : ColoredRibbonSurface C t u}
    (P : RebracketedLayer I G a b) {i j k}
    (p : CouponTransport G X i j a.point a.tangent) (q : CouponTransport G Y i k b.point b.tangent) :
    CouponTransport X Y j k I.endpoint I.tangentEndpoint :=
  p.compare ((P.coupons i).trans q) (fun x _ ↦ congrFun P.points x) (fun x _ v ↦ congrFun P.tangents (x,v))

/-- Choose one smooth motion for all coupons and oriented and directed ribbons in the three layers. -/
theorem exists_rebracketed_layers (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t) (K : ColoredRibbonSurface C t u) :
    let lo := AffineLayer.half 0
    let hi := AffineLayer.half (1/2)
    ∃ I : AmbientIsotopy, Nonempty (RebracketedLayer I G (lo.trans lo) lo) ∧
      Nonempty (RebracketedLayer I H (hi.trans lo) (lo.trans hi)) ∧
      Nonempty (RebracketedLayer I K hi (hi.trans hi)) := by
  intro lo hi
  obtain ⟨a,ha,ga⟩ := G.exists_collar_preserving_ribbon_families
  obtain ⟨b,hb,gb⟩ := H.exists_collar_preserving_ribbon_families
  obtain ⟨c,_,gc⟩ := K.exists_collar_preserving_ribbon_families
  let d := min 1 (min a b)/16
  have hd : 0 < d := div_pos (lt_min zero_lt_one (lt_min ha hb)) (by norm_num)
  have dq : d < 1/4 := by dsimp [d]; linarith [min_le_left 1 (min a b)]
  have da : 4*d ≤ a := by dsimp [d]; linarith [(min_le_right 1 (min a b)).trans (min_le_left ..)]
  have db : 4*d ≤ b := by dsimp [d]; linarith [(min_le_right 1 (min a b)).trans (min_le_right ..)]
  obtain ⟨I,f,endpoint,smooth,pos,onto',onto,one,two,first,middle,last⟩ := exists_layer_height hd dq
  have zero : f 0 = 0 := (first 0 (by linarith)).trans (by ring)
  have end' : f 1 = 1 := (last 1 (by norm_num)).trans (by ring)
  have assemble {v w : List (SignedColor C)} {P : ColoredRibbonSurface C v w}
      (x y : AffineLayer) (d : ℝ) (self : ∀ T : AmbientIsotopy, T.ChangesTopCollar d →
        (∀ V, T.tangentEndpoint '' P.orientedRibbons V = P.orientedRibbons V) ∧
          T.endpoint '' P.surface.ribbonSides = P.surface.ribbonSides ∧
            ∀ i, CouponTransport P P i i T.endpoint T.tangentEndpoint)
      (h₀ : f (x.height 0) = y.height 0) (h₁ : f (x.height 1) = y.height 1)
      (far : ∀ z ∈ Icc (0:ℝ) 1, z < 1-d → f (x.height z) = y.height z) :
      Nonempty (RebracketedLayer I P x y) := by
    obtain ⟨J,collar,points,tangents⟩ := x.exists_reparametrization y I f endpoint smooth pos onto h₀ h₁ d far
    obtain ⟨o,s,q⟩ := self J collar
    exact ⟨J,points,tangents,o,s,q⟩
  have l (z) : lo.height z = z/2 := by dsimp [lo,AffineLayer.half,AffineLayer.height]; ring
  have h (z) : hi.height z = 1/2+z/2 := by dsimp [hi,AffineLayer.half,AffineLayer.height]; ring
  have compose (m n : AffineLayer) (z) : (m.trans n).height z = n.height (m.height z) := by
    dsimp [AffineLayer.trans,AffineLayer.height]; ring
  refine ⟨I,assemble _ _ a ga ?_ ?_ ?_,assemble _ _ b gb ?_ ?_ ?_,assemble _ _ c gc ?_ ?_ ?_⟩
  · norm_num [compose,l,zero]
  · norm_num [compose,l,one]
  · intro z _ zfar
    simp only [compose,l]
    rw [first _ (by linarith)]
    ring
  · norm_num [compose,l,h,one]
  · norm_num [compose,l,h,two]
  · intro z hz zfar
    simp only [compose,l,h]
    rw [middle _ ⟨by linarith [hz.1],by linarith⟩]
    ring
  · norm_num [compose,h,two]
  · norm_num [compose,h,end']
  · intro z hz _
    simp only [compose,h]
    rw [last _ (by linarith [hz.1])]
    ring

end Turaev94.RibbonGraphs

