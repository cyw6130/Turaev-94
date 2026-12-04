/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
public import Turaev94.KirbyCalculus.Presentations

/-!
# Geometric projections of an empty surgery link

An existing complete slicing of the fixed graph gives a surgery presentation
with no new annuli. For the empty presentation of the three-sphere the vertical
slicing provides such a witness. Every possible drawing in that case has zero
bands, coupons, and annuli, so its closed word is the identity of the empty cut.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The stationary isotopy of Euclidean three-space. -/
def SpaceIsotopy.refl : SpaceIsotopy where
  forward := Prod.snd
  backward := Prod.snd
  smooth := contDiff_snd
  smooth_inv := contDiff_snd
  left_inv _ _ _ := rfl
  right_inv _ _ _ := rfl
  start _ := rfl

/-- Keep all charts and colors fixed under the stationary ambient map. -/
def ColoredReplacement.refl (G : ColoredRibbonSurface C [] []) :
    ColoredReplacement (fun p q ↦ q = p) G G where
  bands := Equiv.refl _
  annuli := Equiv.refl _
  coupons := Equiv.refl _
  band_patch _ _ _ := rfl
  band_direction _ := rfl
  band_color _ := rfl
  annulus_patch _ _ _ := rfl
  annulus_direction _ := rfl
  annulus_color _ := rfl
  coupon_patch _ _ _ := rfl
  coupon_boundary _ _ := rfl
  coupon_color _ := HEq.rfl

/-- Adding zero annuli retains the entire graph with its original charts. -/
def AdjoinedAnnuli.empty (G : ColoredRibbonSurface C [] []) : AdjoinedAnnuli G G 0 where
  bands := Equiv.refl _
  coupons := Equiv.refl _
  annuli := Equiv.sumEmpty _ _
  band_eq _ := rfl
  band_color _ := rfl
  coupon_eq _ := rfl
  coupon_ports _ _ := rfl
  coupon_boundary _ _ := rfl
  coupon_color _ := HEq.rfl
  annulus_eq _ := rfl
  annulus_color _ := rfl

namespace ColoredSurgeryProjection

/-- A sliced drawing of the fixed graph gives a surgery projection for an empty link. -/
def ofEmptyLink (P : SurgeryPair C 0) (color : Fin 0 → C) {D : StandardProjection P.graph}
    (d : D.SlicedProjection) : ColoredSurgeryProjection P color where
  whole := P.graph
  drawing := D
  sliced := d
  ambient := SpaceIsotopy.refl
  image := P.graph
  transport := ColoredReplacement.refl _
  retained := P.graph
  match_retained := ColoredMatching.refl _
  pieces := AdjoinedAnnuli.empty _
  reparam i := i.elim0
  matches_core i := i.elim0
  matches_framing i := i.elim0
  matches_color i := i.elim0

/-- The vertical drawing of the empty pair presents the three-sphere. -/
noncomputable def sphere (color : Fin 0 → C) : ColoredSurgeryProjection (SurgeryPair.sphere C) color :=
  ofEmptyLink _ _ (verticalSlicing ([] : List (SignedColor C)))

private theorem readWord_of_no_features {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    {a b : List (SignedColor C)} (slices : Slices D a b) (h : LocalFeature G → False) :
    HEq slices.readWord (RibbonWord.id a) := by
  cases slices with
  | vertical => rfl
  | step S _ => exact (h S.feature).elim

/-- Every surgery projection of the empty pair reads the identity word. -/
theorem readWord_sphere {color : Fin 0 → C}
    (p : ColoredSurgeryProjection (SurgeryPair.sphere C) color) :
    p.sliced.readWord = RibbonWord.id [] := by
  have hb (b : Fin p.whole.surface.bands) : False :=
    Fin.elim0 (p.transport.bands.symm (p.match_retained.bands.symm (p.pieces.bands.symm b)))
  have hq (q : Fin p.whole.surface.coupons) : False :=
    Fin.elim0 (p.transport.coupons.symm (p.match_retained.coupons.symm (p.pieces.coupons.symm q)))
  have ha (a : Fin p.whole.surface.annuli) : False := by
    cases p.pieces.annuli.symm a with
    | inl b => exact Fin.elim0 (p.transport.annuli.symm (p.match_retained.annuli.symm b))
    | inr i => exact i.elim0
  have core (x : p.whole.surface.CorePoint) : False := Sum.elim hb ha x.1
  apply eq_of_heq
  apply readWord_of_no_features
  intro e
  cases e with
  | crossing x _ _ _ _ | minimum x _ | maximum x _ => exact core x
  | coupon q => exact hq q

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C]
  [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Every geometric projection of the empty pair has scalar one. -/
@[simp]
theorem value_sphere (F : TuraevColors K C I) {color : Fin 0 → C}
    (p : ColoredSurgeryProjection (SurgeryPair.sphere C) color) : p.value F = 1 := by
  apply F.unitSchur.injective
  rw [map_one]
  change (Equiv.ofBijective _ F.unitSchur) ((Equiv.ofBijective _ F.unitSchur).symm _) = _
  rw [Equiv.apply_symm_apply]
  change End.of (evalWord p.sliced.readWord) = 1
  rw [readWord_sphere]
  rfl

/-- The Kirby sum of the empty pair is one for every choice of projection. -/
@[simp]
theorem kirbySum_sphere [Fintype I] (F : TuraevColors K C I)
    (p : (c : Fin 0 → I) → ColoredSurgeryProjection (SurgeryPair.sphere C) (F.obj ∘ c)) :
    kirbySum F p = 1 := by
  classical
  simp [kirbySum]

end ColoredSurgeryProjection

end Turaev94.KirbyCalculus
