/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
public import Turaev94.RibbonGraphs.Projection
public import Turaev94.ModularCategories.Basic

/-!
# Colored standard-position presentations of a surgery pair

For II.2.3, the surgery components become colored annuli and retain their
absolute framings. A simultaneous ambient isotopy matches their directed
cores and every piece of the old graph. The writhe of each designated
blackboard annulus certifies its longitude. The measured crossings and
coupon morphisms of the resulting geometric diagram determine its value.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []}

/-- Signed contribution of one geometric event to the blackboard framing of a designated annulus. -/
noncomputable def annulusWritheContribution (G : ColoredRibbonSurface C [] [])
    (a : Fin G.surface.annuli) : Event G → ℤ
  | .crossing p q => if p.1 = .inr a ∧ q.1 = .inr a then
      if 0 < pictureArea (G.surface.tangent p) (G.surface.tangent q) then 1 else -1
    else 0
  | _ => 0

/-- Self-writhe from the actual over/under double points of a completely sliced projection. -/
noncomputable def annulusWrithe {D : StandardProjection G} (d : D.SlicedProjection)
    (a : Fin G.surface.annuli) : ℤ :=
  (d.slices.events.map (annulusWritheContribution G a)).sum

/-- A presentation of the old colored graph inside the union with additional annuli.
Every band and coupon is retained. The annuli partition into the original ones and
the m surgery components. Equalities of charts refer to auxiliary presentations. -/
structure AdjoinedAnnuli (old whole : ColoredRibbonSurface C [] []) (m : ℕ) where
  bands : Fin old.surface.bands ≃ Fin whole.surface.bands
  coupons : Fin old.surface.coupons ≃ Fin whole.surface.coupons
  annuli : Fin old.surface.annuli ⊕ Fin m ≃ Fin whole.surface.annuli
  band_eq : ∀ b, old.surface.band b = whole.surface.band (bands b)
  band_color : ∀ b, old.bandColor b = whole.bandColor (bands b)
  coupon_eq : ∀ q, old.surface.coupon q = whole.surface.coupon (coupons q)
  coupon_ports : ∀ q e, old.surface.attachmentImages q e = whole.surface.attachmentImages (coupons q) e
  coupon_boundary : ∀ q e, old.surface.couponBoundary old.bandColor q e =
    whole.surface.couponBoundary whole.bandColor (coupons q) e
  coupon_color : ∀ q, HEq (old.couponColor q) (whole.couponColor (coupons q))
  annulus_eq : ∀ a, old.surface.annulus a = whole.surface.annulus (annuli (.inl a))
  annulus_color : ∀ a, old.annulusColor a = whole.annulusColor (annuli (.inl a))

/-- The directed core of a geometric annulus expressed in radians. -/
noncomputable def directedCircle (A : Annulus) (θ : ℝ) : Space :=
  A.param ((if A.increasing then θ else -θ) / (2 * Real.pi), 1/2)

/-- A standard-position, completely sliced diagram of the union in II.2.3
for one specified assignment of colors to the framed surgery link. -/
structure ColoredSurgeryProjection {m : ℕ} (P : SurgeryPair C m) (color : Fin m → C) where
  whole : ColoredRibbonSurface C [] []
  drawing : StandardProjection whole
  sliced : drawing.SlicedProjection
  ambient : SpaceIsotopy
  image : ColoredRibbonSurface C [] []
  transport : ColoredReplacement (fun p q ↦ q = ambient.forward (1,p)) P.graph image
  retained : ColoredRibbonSurface C [] []
  match_retained : ColoredMatching AmbientIsotopy.refl image retained
  pieces : AdjoinedAnnuli retained whole m
  reparam : Fin m → AngularReparametrization
  matches_core : ∀ i θ,
    directedCircle (whole.surface.annulus (pieces.annuli (.inr i))) ((reparam i).angle θ) =
      ambient.forward (1, P.link.curve i θ)
  matches_framing : ∀ i, annulusWrithe sliced (pieces.annuli (.inr i)) = P.link.framing i
  matches_color : ∀ i, whole.annulusColor (pieces.annuli (.inr i)) = color i

namespace ColoredSurgeryProjection

variable {K I : Type*} [CommRing K] [Fintype I] [BraidedCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- The scalar of a colored geometric surgery diagram, using its actual slice word. -/
noncomputable def value {m} {P : SurgeryPair C m} {color : Fin m → C}
    (d : ColoredSurgeryProjection P color) (F : TuraevColors K C I) : K :=
  (Equiv.ofBijective (algebraMap K (End (𝟙_ C))) F.unitSchur).symm (End.of d.sliced.evalDiagram)

/-- Sum over all simple-color assignments, each realized as a complete drawing of
the same embedded link and old graph. The geometric representatives can vary. -/
noncomputable def kirbySum {m} {P : SurgeryPair C m} (F : TuraevColors K C I)
    (d : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)) : K := by
  classical
  exact ∑ c, (∏ i, F.colorDim (c i)) * (d c).value F

end ColoredSurgeryProjection

end Turaev94.KirbyCalculus
