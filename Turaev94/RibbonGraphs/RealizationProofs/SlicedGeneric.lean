/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedJuxtaposition

/-!
# Genericity for a juxtaposition with separated event intervals

The two inclusions enumerate all occurring events on the combined picture.
Their height functions agree through second order, also at the periodic seam.
Separating the two families of intervals gives a generic projection of the
actual juxtaposed surface.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set StandardProjection RibbonSurface
open scoped ContDiff

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v r z : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {J : ColoredRibbonSurface C r z}

def mapDiagramEvent (i : Fin G.surface.bands → Fin J.surface.bands) (j : Fin G.surface.annuli → Fin J.surface.annuli)
    (k : Fin G.surface.coupons → Fin J.surface.coupons) : Event G → Event J
  | .crossing p q => .crossing (mapCorePoint i j p) (mapCorePoint i j q)
  | .minimum p => .minimum (mapCorePoint i j p)
  | .maximum p => .maximum (mapCorePoint i j p)
  | .coupon q => .coupon (k q)

/-- The two globally parametrized heights agree along the indicated strand maps. -/
def SameCoreHeights (i : Fin G.surface.bands → Fin J.surface.bands) (j : Fin G.surface.annuli → Fin J.surface.annuli) :=
  ∀ p : G.surface.CorePoint, J.surface.heightFunction (mapCorePoint i j p).1 = G.surface.heightFunction p.1

namespace LateralInclusion

variable {a : ℝ → ℝ} {i j k} (I : LateralInclusion G J a i j k)
    (height : SameCoreHeights i j) (D : StandardProjection G) (P : StandardProjection J)

include I height in
theorem event_occurs_iff (e : Event G) : (mapDiagramEvent i j k e).Occurs ↔ e.Occurs := by
  cases e with
  | crossing p q => exact I.overcrossing_iff p q
  | coupon q => rfl
  | minimum p | maximum p =>
    change _ ∧ _ ↔ _ ∧ _
    have he := height p
    obtain ⟨b|b,t⟩ := p <;>
      dsimp only [mapDiagramEvent,Event.Occurs,mapCorePoint,RibbonSurface.InteriorParameter] at he ⊢ <;> rw [he]

include I in
theorem event_levels (hc : ∀ q, (P.frame (k q)).bottom = (D.frame q).bottom ∧
    (P.frame (k q)).top = (D.frame q).top) (e : Event G) :
    (mapDiagramEvent i j k e).lower P = e.lower D ∧ (mapDiagramEvent i j k e).upper P = e.upper D := by
  cases e with
  | coupon q => exact hc q
  | minimum p | maximum p | crossing p _ =>
    have he := congrArg Prod.snd (I.location p)
    exact ⟨he,he⟩

end LateralInclusion

namespace Juxtaposition

variable {K : ColoredRibbonSurface C (s++u) (t++v)} (T : Juxtaposition G H K)

def leftEvent := mapDiagramEvent (G := G) (J := K) (T.bands ∘ Sum.inl) (T.annuli ∘ Sum.inl) (T.coupons ∘ Sum.inl)
def rightEvent := mapDiagramEvent (G := H) (J := K) (T.bands ∘ Sum.inr) (T.annuli ∘ Sum.inr) (T.coupons ∘ Sum.inr)

variable (hl : SameCoreHeights (T.bands ∘ Sum.inl) (T.annuli ∘ Sum.inl))
    (hr : SameCoreHeights (T.bands ∘ Sum.inr) (T.annuli ∘ Sum.inr))

include T hl hr in
theorem occurs_cases {e : Event K} (h : e.Occurs) :
    (∃ a : Event G, e = T.leftEvent a ∧ a.Occurs) ∨ (∃ b : Event H, e = T.rightEvent b ∧ b.Occurs) := by
  cases e with
  | minimum p =>
    rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ⟨.minimum x,rfl,(T.left.event_occurs_iff hl _).mp h⟩
    · exact .inr ⟨.minimum x,rfl,(T.right.event_occurs_iff hr _).mp h⟩
  | maximum p =>
    rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact .inl ⟨.maximum x,rfl,(T.left.event_occurs_iff hl _).mp h⟩
    · exact .inr ⟨.maximum x,rfl,(T.right.event_occurs_iff hr _).mp h⟩
  | coupon q =>
    obtain ⟨q|q,rfl⟩ := T.coupons.surjective q
    · exact .inl ⟨.coupon q,rfl,trivial⟩
    · exact .inr ⟨.coupon q,rfl,trivial⟩
  | crossing p q =>
    rcases T.crossing_cases h with ⟨x,y,rfl,rfl,h'⟩|⟨x,y,rfl,rfl,h'⟩
    · exact .inl ⟨.crossing x y,rfl,h'⟩
    · exact .inr ⟨.crossing x y,rfl,h'⟩

variable (D : StandardProjection G) (E : StandardProjection H) (P : StandardProjection K)

include hl hr in
theorem generic_of_separated (hd : D.IsGeneric) (he : E.IsGeneric)
    (leftLevels : ∀ a, (T.leftEvent a).lower P = a.lower D ∧ (T.leftEvent a).upper P = a.upper D)
    (rightLevels : ∀ a, (T.rightEvent a).lower P = a.lower E ∧ (T.rightEvent a).upper P = a.upper E)
    (sep : ∀ a : Event G, a.Occurs → ∀ b : Event H, b.Occurs → a.upper D < b.lower E) : P.IsGeneric := by
  refine { finite := ?_,isolated := ?_,critical_extremum := ?_,min_nondegenerate := ?_,max_nondegenerate := ?_ }
  · apply ((hd.finite.image T.leftEvent).union (he.finite.image T.rightEvent)).subset
    intro e ho
    rcases T.occurs_cases hl hr ho with ⟨x,rfl,h⟩|⟨x,rfl,h⟩
    · exact .inl ⟨x,h,rfl⟩
    · exact .inr ⟨x,h,rfl⟩
  · intro a b ha hb hn
    rcases T.occurs_cases hl hr ha with ⟨x,rfl,hx⟩|⟨x,rfl,hx⟩ <;>
      rcases T.occurs_cases hl hr hb with ⟨y,rfl,hy⟩|⟨y,rfl,hy⟩
    · simpa only [(leftLevels _).1,(leftLevels _).2] using hd.isolated x y hx hy (fun e ↦ hn (congrArg _ e))
    · exact .inl (by rw [(leftLevels _).2,(rightLevels _).1]; exact sep _ hx _ hy)
    · exact .inr (by rw [(leftLevels _).2,(rightLevels _).1]; exact sep _ hy _ hx)
    · simpa only [(rightLevels _).1,(rightLevels _).2] using he.isolated x y hx hy (fun e ↦ hn (congrArg _ e))
  · intro p hp
    rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · erw [T.left.tangent T.placement.left_smooth x] at hp
      exact (hd.critical_extremum x hp).imp ((T.left.event_occurs_iff hl (.minimum x)).mpr) ((T.left.event_occurs_iff hl (.maximum x)).mpr)
    · erw [T.right.tangent T.placement.right_smooth x] at hp
      exact (he.critical_extremum x hp).imp ((T.right.event_occurs_iff hr (.minimum x)).mpr) ((T.right.event_occurs_iff hr (.maximum x)).mpr)
  · intro p hp
    rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · erw [hl x]
      have h := hd.min_nondegenerate x ((T.left.event_occurs_iff hl (.minimum x)).mp hp)
      obtain ⟨b|b,t⟩ := x <;> exact h
    · erw [hr x]
      have h := he.min_nondegenerate x ((T.right.event_occurs_iff hr (.minimum x)).mp hp)
      obtain ⟨b|b,t⟩ := x <;> exact h
  · intro p hp
    rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
    · erw [hl x]
      have h := hd.max_nondegenerate x ((T.left.event_occurs_iff hl (.maximum x)).mp hp)
      obtain ⟨b|b,t⟩ := x <;> exact h
    · erw [hr x]
      have h := he.max_nondegenerate x ((T.right.event_occurs_iff hr (.maximum x)).mp hp)
      obtain ⟨b|b,t⟩ := x <;> exact h

end Juxtaposition

namespace LateralPlacement

variable (P : LateralPlacement G.surface H.surface)

theorem sameCoreHeights_left : SameCoreHeights (J := P.coloredSurface) (G := G)
    (fun b ↦ b.castAdd H.surface.bands) (fun a ↦ a.castAdd H.surface.annuli) := by
  rintro ⟨i|i,t⟩ <;> funext z <;> simp [RibbonSurface.heightFunction,mapCorePoint,RibbonSurface.projectedCore,
    RibbonSurface.coreCurve,coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,
    Band.shear,Rectangle.shear,SmoothPatch.shear,Annulus.shear,picture,lateralShift]

theorem sameCoreHeights_right : SameCoreHeights (J := P.coloredSurface) (G := H)
    (Fin.natAdd G.surface.bands) (Fin.natAdd G.surface.annuli) := by
  rintro ⟨i|i,t⟩ <;> funext z <;> simp [RibbonSurface.heightFunction,mapCorePoint,RibbonSurface.projectedCore,
    RibbonSurface.coreCurve,coloredSurface,coloredBase,RibbonSurface.reindexBoundary,surface,combinedPieces,
    Band.shear,Rectangle.shear,SmoothPatch.shear,Annulus.shear,picture,lateralShift]

theorem generic_projection {D : StandardProjection G} {E : StandardProjection H} (hd : D.IsGeneric) (he : E.IsGeneric)
    (L R : ℝ) (hl : ∀ q, ((D.frame q).translate L).Realizes ((G.surface.coupon q).shear P.left_smooth))
    (hr : ∀ q, ((E.frame q).translate R).Realizes ((H.surface.coupon q).shear P.right_smooth))
    (sep : ∀ a : Event G, a.Occurs → ∀ b : Event H, b.Occurs → a.upper D < b.lower E) :
    (P.projection D E L R hl hr).IsGeneric := by
  apply P.juxtaposition.generic_of_separated P.sameCoreHeights_left P.sameCoreHeights_right D E _ hd he _ _ sep
  · apply P.leftInclusion.event_levels
    intro q
    change ((Fin.addCases (motive := fun _ ↦ CouponFrame) (fun b ↦ (D.frame b).translate L)
      (fun b ↦ (E.frame b).translate R) (q.castAdd _)).bottom = _ ∧ _)
    erw [Fin.addCases_left]
    exact ⟨rfl,by change (Fin.addCases (motive := fun _ ↦ CouponFrame) _ _ (q.castAdd _)).top = _
                  rw [Fin.addCases_left]; rfl⟩
  · apply P.rightInclusion.event_levels
    intro q
    change ((Fin.addCases (motive := fun _ ↦ CouponFrame) (fun b ↦ (D.frame b).translate L)
      (fun b ↦ (E.frame b).translate R) (Fin.natAdd _ q)).bottom = _ ∧ _)
    erw [Fin.addCases_right]
    exact ⟨rfl,by change (Fin.addCases (motive := fun _ ↦ CouponFrame) _ _ (Fin.natAdd _ q)).top = _
                  rw [Fin.addCases_right]; rfl⟩

end LateralPlacement

end

end Turaev94.RibbonGraphs
