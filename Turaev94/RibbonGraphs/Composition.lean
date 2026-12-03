/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
public import Turaev94.RibbonGraphs.JoinedBands

/-!
# Geometric characterization of a vertical composite

In I.2.3 the common free bases disappear. Open chains of band pieces become
bands, and closed chains become annuli. The side whose induced boundary
direction follows the directed core identifies the direction even in a closed
chain. Each coupon and each old annulus keeps its orientation and color.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}

/-- The lateral boundary arc whose induced orientation follows the directed core. -/
def Band.directedSide (B : Band) : Set Space :=
  (fun t ↦ B.param (if B.start = .bottom then 1 else 0, t)) '' Icc 0 1

/-- Compression transports points and positive transverse vectors by its differential. -/
noncomputable def compressTangent (a : ℝ) (p : Space × Space) : Space × Space :=
  (compressHeight a p.1, (p.2.1, p.2.2.1, p.2.2.2 / 2))

variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- The color and actual patch of a band in its half of the slab. -/
noncomputable def stackBandData : StackBand G.surface H.surface → ℝ × Band × C
  | .inl i => (0, G.surface.band i, G.bandColor i)
  | .inr i => (1/2, H.surface.band i, H.bandColor i)

/-- The union of the transported, oriented patches of a joined component. -/
noncomputable def joinedOrientation (A : JoinedBand G.surface H.surface) : Set (Space × Space) :=
  ⋃ b : {b : StackBand G.surface H.surface // joinedComponent G.surface H.surface b = A},
    let d := stackBandData G H b.val
    compressTangent d.1 '' d.2.1.orientedSupport

/-- The lateral boundary followed along all the directed pieces of a joined component. -/
noncomputable def joinedSide (A : JoinedBand G.surface H.surface) : Set Space :=
  ⋃ b : {b : StackBand G.surface H.surface // joinedComponent G.surface H.surface b = A},
    let d := stackBandData G H b.val
    compressHeight d.1 '' d.2.1.directedSide

/-- Every band color on a joined component agrees with the displayed color. -/
def carriesColor (A : JoinedBand G.surface H.surface) (V : C) : Prop :=
  ∀ b, joinedComponent G.surface H.surface b = A → (stackBandData G H b).2.2 = V

/-- Preserving a coupon in the vertically compressed half of the slab. -/
structure CompressedCoupon {s₀ t₀ s₁ t₁ : List (SignedColor C)}
    (L : ColoredRibbonSurface C s₀ t₀) (K : ColoredRibbonSurface C s₁ t₁)
    (a : ℝ) (i : Fin L.surface.coupons) (j : Fin K.surface.coupons) : Prop where
  orientation : compressTangent a '' (L.surface.coupon i).orientedSupport =
    (K.surface.coupon j).orientedSupport
  bases : ∀ e, compressHeight a '' (L.surface.coupon i).base e = (K.surface.coupon j).base e
  attachments : ∀ e, (L.surface.attachmentImages i e).map (compressHeight a '' ·) =
    K.surface.attachmentImages j e
  boundary : ∀ e, L.surface.couponBoundary L.bandColor i e = K.surface.couponBoundary K.bandColor j e
  color : HEq (L.couponColor i) (K.couponColor j)

/-- A presentation of exactly the decorated, geometrically rescaled stack of G and H. -/
structure StackedRepresentative (K : ColoredRibbonSurface C r t) where
  bands : {A : JoinedBand G.surface H.surface // ¬A.IsClosed G.surface H.surface} ≃ Fin K.surface.bands
  annuli : (Fin G.surface.annuli ⊕ Fin H.surface.annuli) ⊕
    {A : JoinedBand G.surface H.surface // A.IsClosed G.surface H.surface} ≃ Fin K.surface.annuli
  coupons : Fin G.surface.coupons ⊕ Fin H.surface.coupons ≃ Fin K.surface.coupons
  support : K.surface.support = stackedSupport G.surface H.surface
  band_orientation : ∀ A, (K.surface.band (bands A)).orientedSupport = joinedOrientation G H A.val
  band_direction : ∀ A, (K.surface.band (bands A)).directedSide = joinedSide G H A.val
  band_color : ∀ A, carriesColor G H A.val (K.bandColor (bands A))
  joined_annulus_orientation : ∀ A,
    (K.surface.annulus (annuli (.inr A))).orientedSupport = joinedOrientation G H A.val
  joined_annulus_direction : ∀ A,
    (K.surface.annulus (annuli (.inr A))).directedBoundary = joinedSide G H A.val
  joined_annulus_color : ∀ A, carriesColor G H A.val (K.annulusColor (annuli (.inr A)))
  lower_annulus : ∀ i, let j := annuli (.inl (.inl i))
    (K.surface.annulus j).orientedSupport = compressTangent 0 '' (G.surface.annulus i).orientedSupport ∧
    (K.surface.annulus j).directedBoundary = compressHeight 0 '' (G.surface.annulus i).directedBoundary ∧
    K.annulusColor j = G.annulusColor i
  upper_annulus : ∀ i, let j := annuli (.inl (.inr i))
    (K.surface.annulus j).orientedSupport = compressTangent (1/2) '' (H.surface.annulus i).orientedSupport ∧
    (K.surface.annulus j).directedBoundary = compressHeight (1/2) '' (H.surface.annulus i).directedBoundary ∧
    K.annulusColor j = H.annulusColor i
  lower_coupon : ∀ i, CompressedCoupon G K 0 i (coupons (.inl i))
  upper_coupon : ∀ i, CompressedCoupon H K (1/2) i (coupons (.inr i))

end Turaev94.RibbonGraphs
