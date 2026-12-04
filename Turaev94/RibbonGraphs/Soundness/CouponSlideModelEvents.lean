/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelProjection

/-!
# Local events of the two coupon slide projections

The active comb contributes its crossings in slot order. The coupon is the
only other event. The sign of the passing strand's depth determines which
branch is over, and its positive slope determines the signed crossing word.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set CategoryTheory StandardProjection

variable {C : Type*}

def combColors (s t : List (SignedColor C)) (early : Bool) : List (SignedColor C) := if early then s else t

theorem combColors_length (s t : List (SignedColor C)) (early : Bool) :
    (combColors s t early).length = (if early then s.length else t.length) := by cases early <;> rfl

def toothColor (s t : List (SignedColor C)) : (b : Bool) → Slots s.length t.length b → SignedColor C
  | true, i => s[i]
  | false, j => t[j]

theorem ofFn_toothColor (s t : List (SignedColor C)) (early : Bool) :
    List.ofFn (toothColor s t early) = combColors s t early := by
  cases early <;> exact List.ofFn_getElem

variable [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (a : SignedColor C) {s t : List (SignedColor C)} (early : Bool) (sign : CrossingSign)
variable (f : boundaryObject s ⟶ boundaryObject t)

def feature (i : (Slots s.length t.length early)) : LocalFeature (coloredSurface a s t early sign f) := by
  let p := passPoint a early sign f i
  let q := toothPoint a early sign f i i
  have loc : (coloredSurface a s t early sign f).surface.location p = (coloredSurface a s t early sign f).surface.location q :=
    (location_passPoint ..).trans (location_toothPoint ..).symm
  have hp := (tangent_height_pos a early sign f p).ne'
  have hq := (tangent_height_pos a early sign f q).ne'
  cases sign with
  | pos =>
    exact .crossing p q ⟨loc, by rw [depth_passPoint, depth_toothPoint]; norm_num [lane]⟩ hp hq
  | neg =>
    exact .crossing q p ⟨loc.symm, by rw [depth_toothPoint, depth_passPoint]; norm_num [lane]⟩ hq hp

theorem feature_position (i : (Slots s.length t.length early)) :
    let e := (feature a early sign f i).event
    e.lower (projection a early sign f) = level _ _ early i ∧ e.upper (projection a early sign f) = level _ _ early i ∧
      e.left (projection a early sign f) = slotX early i ∧ e.right (projection a early sign f) = slotX early i := by
  cases sign with
  | pos =>
    have h := location_passPoint a early .pos f i
    exact ⟨congrArg Prod.snd h, congrArg Prod.snd h, congrArg Prod.fst h, congrArg Prod.fst h⟩
  | neg =>
    have h := location_toothPoint a early .neg f i i
    exact ⟨congrArg Prod.snd h, congrArg Prod.snd h, congrArg Prod.fst h, congrArg Prod.fst h⟩

theorem feature_read (i : (Slots s.length t.length early)) : (feature a early sign f i).read =
    ⟨_, _, RibbonWord.crossing sign a (toothColor s t early i)⟩ := by
  have slope : ((coloredSurface a s t early sign f).surface.tangent (toothPoint a early sign f i i)).1 / ((coloredSurface a s t early sign f).surface.tangent (toothPoint a early sign f i i)).2 <
      ((coloredSurface a s t early sign f).surface.tangent (passPoint a early sign f i)).1 / ((coloredSurface a s t early sign f).surface.tangent (passPoint a early sign f i)).2 := by
    have ht : (coloredSurface a s t early sign f).surface.tangent (toothPoint a early sign f i i) = (0,1/3) := by
      rw [toothPoint, tangent_point]
      cases early <;> rfl
    rw [ht,passPoint,tangent_point]
    simpa only [centerVelocity,passParam,zero_div,div_one] using (pass_at_level _ _ early i sign).2.2
  have colors : colorAt a s t (tooth early i) = toothColor s t early i := by cases early <;> rfl
  cases sign with
  | pos =>
    change (if _ then _ else _) = _
    rw [ite_eq_left slope]
    erw [regularColor_point a early .pos f none, regularColor_point a early .pos f (tooth early i), colors]
    rfl
  | neg =>
    change (if _ then _ else _) = _
    rw [ite_eq_right slope.not_gt]
    erw [regularColor_point a early .neg f none, regularColor_point a early .neg f (tooth early i), colors]
    rfl

theorem occurs_iff (e : Event (coloredSurface a s t early sign f)) : e.Occurs ↔ e = .coupon (0 : Fin 1) ∨ ∃ i, e = (feature a early sign f i).event := by
  constructor
  · intro h
    cases e with
    | minimum p | maximum p => exact (height_deriv_ne a early sign f p h.2.deriv_eq_zero).elim
    | coupon q => exact .inl (congrArg Event.coupon (Subsingleton.elim (α := Fin 1) q 0))
    | crossing p q =>
      have ne : p ≠ q := fun eq ↦ h.2.ne (congrArg (coloredSurface a s t early sign f).surface.depthCoord eq)
      obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := crossing_cases a early sign f ne h.1
      · refine .inr ⟨i,?_⟩
        have lt := h.2
        rw [depth_passPoint,depth_toothPoint] at lt
        cases sign with
        | pos => rfl
        | neg => norm_num [lane] at lt
      · refine .inr ⟨i,?_⟩
        have lt := h.2
        rw [depth_toothPoint,depth_passPoint] at lt
        cases sign with
        | neg => rfl
        | pos => norm_num [lane] at lt
  · rintro (rfl|⟨i,rfl⟩)
    · trivial
    · exact LocalFeature.occurs _

theorem crossing_coupon_order (i : (Slots s.length t.length early)) :
    if early then ((feature a early sign f i).event).upper (projection a early sign f) < 1/3
      else 2/3 < ((feature a early sign f i).event).lower (projection a early sign f) := by
  have h := level_mem _ _ early i
  obtain ⟨lo,hi,_⟩ := feature_position a early sign f i
  rw [lo,hi]
  cases early <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> linarith [h.1,h.2]

theorem isGeneric : (projection a early sign f).IsGeneric where
  finite := ((Set.finite_singleton (.coupon (0 : Fin 1) : Event (coloredSurface a s t early sign f))).union (Set.finite_range (fun i ↦ (feature a early sign f i).event))).subset
    (fun e he ↦ ((occurs_iff a early sign f e).mp he).imp_right (fun ⟨i,h⟩ ↦ ⟨i,h.symm⟩))
  isolated := by
    intro e g he hg ne
    obtain rfl|⟨i,rfl⟩ := (occurs_iff a early sign f e).mp he <;>
      obtain rfl|⟨j,rfl⟩ := (occurs_iff a early sign f g).mp hg
    · exact (ne rfl).elim
    · have h := crossing_coupon_order a early sign f j
      cases early
      · exact .inl h
      · exact .inr h
    · have h := crossing_coupon_order a early sign f i
      cases early
      · exact .inr h
      · exact .inl h
    · obtain ⟨li,ui,_⟩ := feature_position a early sign f i
      obtain ⟨lj,uj,_⟩ := feature_position a early sign f j
      rw [ui,lj,uj,li]
      exact (lt_or_gt_of_ne (show i ≠ j by rintro rfl; exact ne rfl)).imp
        (fun h ↦ level_strictMono _ _ early h) (fun h ↦ level_strictMono _ _ early h)
  critical_extremum p h := ((tangent_height_pos a early sign f p).ne' h).elim
  min_nondegenerate p h := (height_deriv_ne a early sign f p h.2.deriv_eq_zero).elim
  max_nondegenerate p h := (height_deriv_ne a early sign f p h.2.deriv_eq_zero).elim

end Turaev94.RibbonGraphs.CouponSlide
