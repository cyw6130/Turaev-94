/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.ProjectionProofs.LocalMoves

/-!
# Reading a slicing with no strands

Every feature of a graph made entirely of coupons is a coupon with empty
boundary on both bases. Reading its height slices therefore composes scalar
words. Interchange makes the result independent of the order of the coupons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory MonoidalCategory RibbonWord Set

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {D : StandardProjection G}

/-- Crossing a pair of scalar events in height preserves their composite, by interchange. -/
theorem scalar_comp_comm (f g : RibbonWord (C := C) [] []) (mode : Bool) :
    WordEquiv mode (f.comp g) (g.comp f) := by
  have right (w : RibbonWord (C := C) [] []) :
      WordEquiv mode (w.tensor (.id [])) w := WordEquiv.tensorUnitRight w
  exact ((right f).comp (WordEquiv.tensorUnitLeft g)).symm.trans
    ((WordEquiv.exchange_levels f g).trans ((WordEquiv.tensorUnitLeft g).comp (right f)))

/-- Composition in increasing order of the events listed. -/
def scalarProduct : List (RibbonWord (C := C) [] []) → RibbonWord (C := C) [] []
  | [] => .id []
  | w :: ws => w.comp (scalarProduct ws)

theorem scalarProduct_perm {xs ys : List (RibbonWord (C := C) [] [])} (hp : xs.Perm ys)
    (mode : Bool) : WordEquiv mode (scalarProduct xs) (scalarProduct ys) := by
  induction hp with
  | nil => exact .refl _
  | cons w _ ih => exact (WordEquiv.refl w).comp ih
  | swap f g l =>
    exact (WordEquiv.assoc _ _ _).symm.trans
      (((scalar_comp_comm g f mode).comp (.refl (scalarProduct l))).trans (.assoc _ _ _))
  | trans _ _ hf hg => exact hf.trans hg

private theorem no_band (hb : G.surface.bands = 0) (b : Fin G.surface.bands) : False :=
  Nat.not_lt_zero _ (lt_of_lt_of_eq b.isLt hb)

theorem boundaries_eq_nil_of_bands_eq_zero (hb : G.surface.bands = 0) : s = [] ∧ t = [] := by
  have hi (i : Fin s.length) := no_band hb (G.surface.ends.symm (.input i)).1
  have ho (i : Fin t.length) := no_band hb (G.surface.ends.symm (.output i)).1
  exact ⟨by cases s with | nil => rfl | cons _ _ => exact (hi 0).elim,
         by cases t with | nil => rfl | cons _ _ => exact (ho 0).elim⟩

/-- Without bands or annuli there are no core parameters, including on the cuts. -/
theorem isEmpty_corePoint (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0) :
    IsEmpty G.surface.CorePoint := by
  constructor
  intro p
  obtain ⟨b | a, _⟩ := p
  · exact no_band hb b
  · exact Nat.not_lt_zero _ (lt_of_lt_of_eq a.isLt ha)

theorem couponBoundary_eq_nil_of_bands_eq_zero (hb : G.surface.bands = 0)
    (q : Fin G.surface.coupons) (e : Base) :
    G.surface.couponBoundary G.bandColor q e = [] := by
  apply List.eq_nil_iff_length_eq_zero.mpr
  rw [RibbonSurface.couponBoundary, List.length_ofFn]
  by_contra h
  exact no_band hb (G.surface.ends.symm (.coupon q e ⟨0, Nat.pos_of_ne_zero h⟩)).1

/-- The actual coupon with its two empty boundaries written as such. -/
def couponScalar (hb : G.surface.bands = 0) (q : Fin G.surface.coupons) :
    RibbonWord (C := C) [] [] :=
  (ofGenerator (.coupon (G.couponColor q))).castBoundary
    (couponBoundary_eq_nil_of_bands_eq_zero hb q .bottom)
    (couponBoundary_eq_nil_of_bands_eq_zero hb q .top)

/-- With no strands, each occurring event supplies a coupon index. -/
def Event.couponIndex (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0) :
    Event G → Fin G.surface.coupons
  | .crossing p _ | .minimum p | .maximum p => ((isEmpty_corePoint hb ha).false p).elim
  | .coupon q => q

theorem Event.coupon_couponIndex (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0)
    (e : Event G) : Event.coupon (e.couponIndex hb ha) = e := by
  cases e with
  | coupon => rfl
  | crossing p _ | minimum p | maximum p => exact ((isEmpty_corePoint hb ha).false p).elim

private theorem colors_eq_nil (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0)
    {z R} (L : CutContext G z R) : L.colors = [] := by
  have h : L.points = [] := List.eq_nil_iff_forall_not_mem.mpr (fun p ↦ ((isEmpty_corePoint hb ha).false p).elim)
  apply List.eq_nil_iff_length_eq_zero.mpr
  rw [CutContext.colors, List.length_map, List.length_attach, h, List.length_nil]

private theorem scalar_slice (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0)
    (S : HorizontalSlice D) : ∃ (hs : S.bottom = []) (ht : S.top = []),
      WordEquiv true (S.word.castBoundary hs ht) (couponScalar hb (S.feature.event.couponIndex hb ha)) := by
  obtain ⟨f,L,R⟩ := S
  cases f with
  | crossing p _ | minimum p | maximum p => exact ((isEmpty_corePoint hb ha).false p).elim
  | coupon q =>
    let w : RibbonWord _ _ := ofGenerator (.coupon (G.couponColor q))
    have aux {a b : List (SignedColor C)} (v : RibbonWord a b) (ha : a = []) (hb : b = [])
        (l r : List (SignedColor C)) (hl : l = []) (hr : r = []) :
        ∃ (hs : (l ++ a) ++ r = []) (ht : (l ++ b) ++ r = []),
          WordEquiv true ((((RibbonWord.id l).tensor v).tensor (.id r)).castBoundary hs ht)
            (v.castBoundary ha hb) := by
      subst a b l r
      exact ⟨rfl, rfl, (WordEquiv.tensorUnitRight _).trans (.tensorUnitLeft _)⟩
    exact aux w (couponBoundary_eq_nil_of_bands_eq_zero hb q .bottom)
      (couponBoundary_eq_nil_of_bands_eq_zero hb q .top) _ _
      (colors_eq_nil hb ha L) (colors_eq_nil hb ha R)

private theorem castBoundary_comp {a b c : List (SignedColor C)} (f : RibbonWord a b)
    (g : RibbonWord b c) (ha : a = []) (hb : b = []) (hc : c = []) :
    (f.comp g).castBoundary ha hc = (f.castBoundary ha hb).comp (g.castBoundary hb hc) := by
  subst a b c
  rfl

theorem Slices.wordEquiv_scalarProduct {a b} (S : Slices D a b) (hb : G.surface.bands = 0)
    (ha : G.surface.annuli = 0) (ht : b = []) :
    ∃ hs : a = [], WordEquiv true (S.readWord.castBoundary hs ht)
      (scalarProduct (S.events.map (fun e ↦ couponScalar hb (e.couponIndex hb ha)))) := by
  induction S with
  | vertical =>
    subst_vars
    exact ⟨rfl, .refl _⟩
  | step L _ ih =>
    obtain ⟨bot, mid, hw⟩ := scalar_slice hb ha L
    obtain ⟨_, tail⟩ := ih ht
    refine ⟨bot, ?_⟩
    rw [Slices.readWord, castBoundary_comp _ _ bot mid ht]
    exact hw.comp tail

end

end Turaev94.RibbonGraphs.StandardProjection
