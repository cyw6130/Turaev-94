/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainNormalization
public import Turaev94.RibbonGraphs.CategoryProofs.ChainField
public import Turaev94.RibbonGraphs.Composition

/-!
# Changing the band and annulus charts on a colored surface

A chart change preserving the oriented sheets, directed boundaries and band
bases leaves the ports and the coupon labels available at the same indices.
This permits the joined components to use charts with explicit core parameters.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

/-- Replacement parametrizations of the directed strands of a ribbon surface. -/
structure RibbonSurface.StrandCharts (K : RibbonSurface k l) where
  band : Fin K.bands → Band
  annulus : Fin K.annuli → Annulus
  band_eq : ∀ b, (K.band b).SamePresentation (band b)
  annulus_support : ∀ a, (annulus a).support = (K.annulus a).support
  annulus_orientation : ∀ a, (annulus a).orientedSupport = (K.annulus a).orientedSupport
  annulus_direction : ∀ a, (annulus a).directedBoundary = (K.annulus a).directedBoundary

namespace RibbonSurface.StrandCharts

variable {K : RibbonSurface k l} (T : K.StrandCharts)

/-- The pieces with the selected parametrizations and the original numbering. -/
def pieces : RibbonPieces := { K.toRibbonPieces with band := T.band, annulus := T.annulus }

theorem support_eq : T.pieces.support = K.support := by
  simp only [pieces,RibbonPieces.support,fun b ↦ (T.band_eq b).support,T.annulus_support]

/-- Reassemble the same incidences with the new charts. -/
def surface : RibbonSurface k l where
  toRibbonPieces := T.pieces
  arity := K.arity
  ends := K.ends
  interval := K.interval
  ordered := K.ordered
  base_eq b e := ((T.band_eq b).bases e).trans (K.base_eq b e)
  disjoint_bands i j h := by
    change Disjoint (T.band i).support (T.band j).support
    rw [(T.band_eq i).support,(T.band_eq j).support]
    exact K.disjoint_bands h
  disjoint_annuli i j h := by
    change Disjoint (T.annulus i).support (T.annulus j).support
    rw [T.annulus_support i,T.annulus_support j]
    exact K.disjoint_annuli h
  disjoint_coupons := K.disjoint_coupons
  band_annulus b a := by
    change Disjoint (T.band b).support (T.annulus a).support
    rw [(T.band_eq b).support,T.annulus_support a]
    exact K.band_annulus b a
  coupon_annulus q a := by
    change Disjoint (K.coupon q).support (T.annulus a).support
    rw [T.annulus_support a]
    exact K.coupon_annulus q a
  band_coupon b q p := by
    change p ∈ (T.band b).support ∩ (K.coupon q).support ↔
      ∃ e side i, K.ends (b,e) = .coupon q side i ∧ p ∈ (T.band b).base e
    simp only [(T.band_eq b).support,(T.band_eq b).bases]
    exact K.band_coupon b q p
  in_slab := T.support_eq ▸ K.in_slab
  smooth_seams := T.support_eq ▸ K.smooth_seams
  collars := T.support_eq ▸ K.collars
  orientation := by
    obtain ⟨v,hv,hb,ha,hq,hbd⟩ := K.orientation
    refine ⟨v,T.support_eq ▸ hv,?_,?_,hq,T.support_eq ▸ hbd⟩
    · intro b p hp
      apply ((T.band b).toRectangle.mem_orientedSupport_iff hp _).mp
      rw [(T.band_eq b).orientation]
      have mem : (T.band b).param p ∈ (K.band b).support := by
        rw [← (T.band_eq b).support]
        exact mem_image_of_mem _ hp
      obtain ⟨q,hq,he⟩ := mem
      exact ⟨q,hq,he,by change 0 < orientedVolume _ _ (v ((T.band b).param p)); rw [← he]; exact hb b q hq⟩
    · intro a p hp
      apply ((T.annulus a).mem_orientedSupport_iff hp _).mp
      rw [T.annulus_orientation a]
      have mem : (T.annulus a).param p ∈ (K.annulus a).support := by
        rw [← T.annulus_support a]
        exact mem_image_of_mem _ hp
      obtain ⟨q,hq,he⟩ := mem
      exact ⟨q,hq,he,by change 0 < orientedVolume _ _ (v ((T.annulus a).param p)); rw [← he]; exact ha a q hq⟩

variable {C : Type*}

theorem signedColor_eq (colors : Fin K.bands → C) (p : Port k l K.coupons K.arity) :
    T.surface.signedColor colors p = K.signedColor colors p := by
  have away : decide ((T.band (K.ends.symm p).1).start = (K.ends.symm p).2) =
      decide ((K.band (K.ends.symm p).1).start = (K.ends.symm p).2) := by
    rw [(T.band_eq _).start]
  cases p with
  | input i | output i =>
    dsimp only [RibbonSurface.signedColor]
    erw [away]
    split_ifs <;> rfl
  | coupon q a i =>
    cases a <;> dsimp only [RibbonSurface.signedColor] <;> erw [away] <;> split_ifs <;> rfl

theorem couponBoundary_eq (colors : Fin K.bands → C) (q : Fin K.coupons) (a : Base) :
    T.surface.couponBoundary colors q a = K.couponBoundary colors q a := by
  exact congrArg List.ofFn (funext fun i ↦ T.signedColor_eq colors (.coupon q a i))

end RibbonSurface.StrandCharts

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}

/-- The same strand colors and coupon labels in the selected charts. -/
def ColoredRibbonSurface.withStrandCharts (K : ColoredRibbonSurface C r t)
    (T : K.surface.StrandCharts) : ColoredRibbonSurface C r t where
  surface := T.surface
  bandColor := K.bandColor
  annulusColor := K.annulusColor
  input_colors i := (T.signedColor_eq ..).trans (K.input_colors i)
  output_colors i := (T.signedColor_eq ..).trans (K.output_colors i)
  couponColor q := cast (by rw [T.couponBoundary_eq K.bandColor q .bottom,T.couponBoundary_eq K.bandColor q .top]) (K.couponColor q)

variable {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
  {K : ColoredRibbonSurface C r t}

/-- Replacing the strand charts preserves the decorated geometric stack. -/
def StackedRepresentative.withStrandCharts (S : StackedRepresentative G H K)
    (T : K.surface.StrandCharts) : StackedRepresentative G H (K.withStrandCharts T) where
  bands := S.bands
  annuli := S.annuli
  coupons := S.coupons
  support := T.support_eq.trans S.support
  band_orientation A := (T.band_eq _).orientation.trans (S.band_orientation A)
  band_direction A := (T.band_eq _).direction.trans (S.band_direction A)
  band_color := S.band_color
  joined_annulus_orientation A := (T.annulus_orientation _).trans (S.joined_annulus_orientation A)
  joined_annulus_direction A := (T.annulus_direction _).trans (S.joined_annulus_direction A)
  joined_annulus_color := S.joined_annulus_color
  lower_annulus i := ⟨(T.annulus_orientation _).trans (S.lower_annulus i).1,
    (T.annulus_direction _).trans (S.lower_annulus i).2.1,(S.lower_annulus i).2.2⟩
  upper_annulus i := ⟨(T.annulus_orientation _).trans (S.upper_annulus i).1,
    (T.annulus_direction _).trans (S.upper_annulus i).2.1,(S.upper_annulus i).2.2⟩
  lower_coupon i := { S.lower_coupon i with
    boundary := fun a ↦ ((S.lower_coupon i).boundary a).trans (T.couponBoundary_eq ..).symm
    color := ((S.lower_coupon i).color).trans (cast_heq _ (K.couponColor _)).symm }
  upper_coupon i := { S.upper_coupon i with
    boundary := fun a ↦ ((S.upper_coupon i).boundary a).trans (T.couponBoundary_eq ..).symm
    color := ((S.upper_coupon i).color).trans (cast_heq _ (K.couponColor _)).symm }

end Turaev94.RibbonGraphs
