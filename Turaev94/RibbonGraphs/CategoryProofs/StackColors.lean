/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Elementary

/-!
# Colors of bands across a stacking seam

The common signed boundary word identifies the two incident colors at every slot.
Consequently each joined band component has one color, including a component
that closes into an annulus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*}

theorem RibbonSurface.strandColor_signedColor (G : RibbonSurface k l)
    (colors : Fin G.bands → C) (p : Port k l G.coupons G.arity) :
    strandColor (G.signedColor colors p) = colors (G.ends.symm p).1 := by
  unfold RibbonSurface.signedColor
  generalize G.ends.symm p = a
  obtain ⟨b,e⟩ := a
  dsimp only
  rw [apply_ite strandColor]
  exact ite_self _

variable [Category* C] [MonoidalCategory C] [RightRigidCategory C] {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

theorem stackBandData_color_eq_of_meetsAtSeam {b c : StackBand G.surface H.surface}
    (h : meetsAtSeam G.surface H.surface b c) :
    (stackBandData G H b).2.2 = (stackBandData G H c).2.2 := by
  obtain ⟨i, rfl, rfl⟩ := h
  change G.bandColor _ = H.bandColor _
  rw [← G.surface.strandColor_signedColor G.bandColor (.output i),
    ← H.surface.strandColor_signedColor H.bandColor (.input i), G.output_colors, H.input_colors]

/-- The object coloring an open or closed chain of band pieces. -/
noncomputable def JoinedBand.color (A : JoinedBand G.surface H.surface) : C :=
  Quotient.lift (fun b ↦ (stackBandData G H b).2.2) (fun _ _ h ↦ by
    induction h with
    | rel _ _ h => exact stackBandData_color_eq_of_meetsAtSeam G H h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij) A

theorem JoinedBand.carriesColor_iff (A : JoinedBand G.surface H.surface) (V : C) :
    carriesColor G H A V ↔ A.color G H = V := by
  induction A using Quotient.inductionOn with
  | _ a =>
    constructor
    · exact fun h ↦ h a rfl
    · intro h b hb
      exact (congrArg (JoinedBand.color G H) hb).trans h

theorem StackedRepresentative.coupons_eq_add {L : ColoredRibbonSurface C r t}
    (K : StackedRepresentative G H L) :
    L.surface.coupons = G.surface.coupons + H.surface.coupons := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr K.coupons).symm

end Turaev94.RibbonGraphs
