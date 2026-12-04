/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelEvents
import Turaev94.RibbonGraphs.RealizationProofs.SlicedFeature

/-!
# Horizontal cuts at the coupon slide events

At a crossing, the teeth preceding and following the crossed tooth form the
two ordinary contexts. At the coupon, the passing core is the only ordinary
branch and the transported label reads as the original morphism.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set CategoryTheory StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (a : SignedColor C) {s t : List (SignedColor C)} (early : Bool) (sign : CrossingSign)
variable (f : boundaryObject s ⟶ boundaryObject t)

theorem exists_context_of_points {A B : List (SignedColor C)} {G : ColoredRibbonSurface C A B}
    {ι : Type*} (xs : List ι) (p : ι → G.surface.CorePoint) (c : ι → SignedColor C)
    {z : ℝ} {R : Set ℝ}
    (complete : ∀ q, q ∈ xs.map p ↔ (G.surface.location q).2 = z ∧ (G.surface.location q).1 ∈ R)
    (ord : xs.Pairwise (fun i j ↦ (G.surface.location (p i)).1 < (G.surface.location (p j)).1))
    (reg : ∀ q : G.surface.CorePoint, (G.surface.tangent q).2 ≠ 0)
    (col : ∀ i, regularColor G (p i) (reg _) = c i) :
    ∃ K : CutContext G z R, K.colors = xs.map c := by
  let K : CutContext G z R := ⟨xs.map p, complete, List.pairwise_map.mpr ord, fun q _ ↦ reg q⟩
  refine ⟨K,List.ext_getElem (by simp [K,CutContext.colors]) ?_⟩
  intro i hi hj
  simp only [K,CutContext.colors,List.getElem_map,List.getElem_attach]
  apply col

private theorem crossing_context (i : Slots s.length t.length early) (R : Set ℝ)
    (xs : List (Slots s.length t.length early)) (ord : xs.Pairwise (· < ·))
    (outside : slotX early i ∉ R) (mem : ∀ j, j ∈ xs ↔ slotX early j ∈ R) :
    ∃ K : CutContext (coloredSurface a s t early sign f) (level _ _ early i) R,
      K.colors = xs.map (toothColor s t early) := by
  apply exists_context_of_points xs (toothPoint a early sign f i) (reg := fun p ↦ (tangent_height_pos a early sign f p).ne')
  · intro p
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      rw [location_toothPoint]
      exact ⟨rfl,(mem j).mp hj⟩
    · rintro ⟨hz,hx⟩
      obtain rfl|⟨j,rfl⟩ := fiber_at_level a early sign f i p hz
      · rw [location_passPoint] at hx
        exact (outside hx).elim
      · rw [location_toothPoint] at hx
        exact List.mem_map.mpr ⟨j,(mem j).mpr hx,rfl⟩
  · simpa only [location_toothPoint] using ord.imp (fun h ↦ slotX_strictMono _ _ early h)
  · intro j
    rw [toothPoint,regularColor_point]
    cases early <;> rfl

theorem exists_crossing_slice (i : Slots s.length t.length early) (L R : List (Slots s.length t.length early))
    (split : L ++ i :: R = List.finRange _) :
    ∃ S : HorizontalSlice (projection a early sign f), S.feature = feature a early sign f i ∧
      S.leftContext.colors = L.map (toothColor s t early) ∧ S.rightContext.colors = R.map (toothColor s t early) := by
  have ord := List.pairwise_lt_finRange (if early then s.length else t.length)
  rw [← split] at ord
  obtain ⟨lo,rr,across⟩ := List.pairwise_append.mp ord
  obtain ⟨above,ro⟩ := List.pairwise_cons.mp rr
  have below : ∀ j ∈ L, j < i := fun j hj ↦ across j hj i (.head _)
  have all (j : Slots s.length t.length early) : j ∈ L ∨ j = i ∨ j ∈ R := by
    have m := List.mem_finRange j
    rwa [← split,List.mem_append,List.mem_cons] at m
  have mono := slotX_strictMono s.length t.length early
  obtain ⟨ll,hl⟩ := crossing_context a early sign f i (Iio _) L lo (lt_irrefl _) (by
    intro j
    refine ⟨fun hj ↦ mono (below j hj),fun hj ↦ ?_⟩
    have lt := mono.lt_iff_lt.mp hj
    exact (all j).resolve_right (by rintro (rfl|hr); exacts [lt_irrefl _ lt, (above j hr).not_gt lt]))
  obtain ⟨rr,hr⟩ := crossing_context a early sign f i (Ioi _) R ro (lt_irrefl _) (by
    intro j
    refine ⟨fun hj ↦ mono (above j hj),fun hj ↦ ?_⟩
    have lt := mono.lt_iff_lt.mp hj
    rcases all j with h|rfl|h
    · exact ((below j h).not_gt lt).elim
    · exact (lt_irrefl _ lt).elim
    · exact h)
  obtain ⟨hlo,hhi,hleft,hright⟩ := feature_position a early sign f i
  have assemble {z x y : ℝ} (hz : z = level _ _ early i) (hx : x = slotX early i) (hy : y = slotX early i) :
      ∃ (l : CutContext (coloredSurface a s t early sign f) z (Iio x))
        (r : CutContext (coloredSurface a s t early sign f) z (Ioi y)),
          l.colors = L.map (toothColor s t early) ∧ r.colors = R.map (toothColor s t early) := by
    subst z x y
    exact ⟨ll,rr,hl,hr⟩
  obtain ⟨l,r,lh,rh⟩ := assemble ((congrArg (· / 2) (congrArg₂ (· + ·) hlo hhi)).trans (by ring)) hleft hright
  exact ⟨⟨_,l,r⟩,rfl,lh,rh⟩

private def middle : Icc (0:ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩

private theorem fiber_at_coupon (p : (coloredSurface a s t early sign f).surface.CorePoint)
    (h : ((coloredSurface a s t early sign f).surface.location p).2 = 1/2) :
    p = point a early sign f none middle := by
  obtain ⟨idx,u,rfl⟩ := exists_point a early sign f p
  rw [location_point] at h
  rcases idx with _ | (i|j)
  · exact congrArg (point a early sign f none) (Subtype.ext h)
  · change u.val / 3 = 1/2 at h
    linarith [u.property.2]
  · change 2/3 + u.val / 3 = 1/2 at h
    linarith [u.property.1]

private theorem coupon_context (R : Set ℝ) [Decidable ((1 + passOffset s.length t.length early (1/2)) ∈ R)] :
    ∃ K : CutContext (coloredSurface a s t early sign f) (1/2) R,
      K.colors = if 1 + passOffset s.length t.length early (1/2) ∈ R then [a] else [] := by
  let p := point a early sign f none middle
  have loc : (coloredSurface a s t early sign f).surface.location p = (1+passOffset _ _ early (1/2),1/2) :=
    location_point a early sign f none middle
  split_ifs with hx
  · apply exists_context_of_points [()] (fun _ ↦ p) (fun _ ↦ a) (reg := fun q ↦ (tangent_height_pos a early sign f q).ne')
    · intro q
      simp only [List.map_cons,List.map_nil,List.mem_singleton]
      refine ⟨?_,fun h ↦ fiber_at_coupon a early sign f q h.1⟩
      rintro rfl
      exact ⟨congrArg Prod.snd loc,loc ▸ hx⟩
    · simp
    · exact fun _ ↦ regularColor_point a early sign f none middle _
  · apply exists_context_of_points ([] : List Unit) (fun _ ↦ p) (fun _ ↦ a) (reg := fun q ↦ (tangent_height_pos a early sign f q).ne')
    · intro q
      simp only [List.map_nil,List.not_mem_nil,false_iff]
      rintro ⟨hz,hr⟩
      rw [fiber_at_coupon a early sign f q hz,show point a early sign f none middle = p from rfl,loc] at hr
      exact hx hr
    · simp
    · exact fun _ ↦ regularColor_point a early sign f none middle _

theorem coupon_feature_read :
    (LocalFeature.coupon (G := coloredSurface a s t early sign f) (0 : Fin 1)).read =
      ⟨s,t,RibbonWord.ofGenerator (.coupon f)⟩ := by
  let hu := couponBoundary_eq a s t early sign 0 .bottom
  let hv := couponBoundary_eq a s t early sign 0 .top
  apply LocalFeature.coupon_read_eq _ _ hu hv
  have transport {u v : List (SignedColor C)} (hs : u = s) (ht : v = t) :
      HEq (eqToHom (congrArg boundaryObject hs) ≫ f ≫ eqToHom (congrArg boundaryObject ht.symm)) f := by
    subst u v
    simp
  exact transport hu hv

theorem exists_coupon_slice :
    ∃ S : HorizontalSlice (projection a early sign f), S.feature = .coupon (0 : Fin 1) ∧
      S.leftContext.colors = (if early then [] else [a]) ∧ S.rightContext.colors = (if early then [a] else []) := by
  classical
  have hx := pass_at_coupon s.length t.length early (z := 1/2) (by constructor <;> norm_num)
  have bounds : (0 : ℝ) ≤ ElementaryCoupon.span (s.length+1) t.length := by
    unfold ElementaryCoupon.span
    positivity
  obtain ⟨l,hl⟩ := coupon_context a early sign f (Iio 0)
  obtain ⟨r,hr⟩ := coupon_context a early sign f (Ioi (ElementaryCoupon.span (s.length+1) t.length))
  have mid : ((1/3 : ℝ)+2/3)/2 = 1/2 := by norm_num
  have assemble {z : ℝ} (hz : z = 1/2) :
      ∃ (ll : CutContext (coloredSurface a s t early sign f) z (Iio 0))
        (rr : CutContext (coloredSurface a s t early sign f) z (Ioi (ElementaryCoupon.span (s.length+1) t.length))),
        ll.colors = l.colors ∧ rr.colors = r.colors := by subst z; exact ⟨l,r,rfl,rfl⟩
  obtain ⟨ll,rr,el,er⟩ := assemble mid
  refine ⟨⟨.coupon (0 : Fin 1),ll,rr⟩,rfl,?_,?_⟩ <;> dsimp only
  · refine el.trans (hl.trans ?_)
    cases early with
    | false => exact ite_eq_left hx
    | true => exact ite_eq_right (not_lt.mpr (bounds.trans hx.le))
  · refine er.trans (hr.trans ?_)
    cases early with
    | false => exact ite_eq_right (not_lt.mpr (hx.le.trans bounds))
    | true => exact ite_eq_left hx

end Turaev94.RibbonGraphs.CouponSlide
