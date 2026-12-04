/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LinkingCrossings
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The linking number using a regular representative

A pair may have a singular projection, for instance at the directed boundary
of a wide annulus. Use a smooth deformation through disjoint pairs to a regular
drawing. Its signed count is independent of the regular representative.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.PeriodicSpaceCurve

open RibbonGraphs Set Function Real
open scoped ContDiff

/-- A smooth family of parametrized loops joining the given loops, in turns. -/
structure Homotopy (a b : PeriodicSpaceCurve) where
  point : ℝ × ℝ → Space
  smooth : ContDiff ℝ ∞ point
  periodic : ∀ t, Periodic (fun s ↦ point (t,s)) 1
  start : ∀ s, point (0,s) = a.point s
  finish : ∀ s, point (1,s) = b.point s

namespace Homotopy

variable {a b c : PeriodicSpaceCurve}

/-- The stationary loop homotopy. -/
def refl (a : PeriodicSpaceCurve) : a.Homotopy a where
  point z := a.point z.2
  smooth := a.smooth.comp contDiff_snd
  periodic _ := a.periodic
  start _ := rfl
  finish _ := rfl

/-- Traverse the same loop homotopy in reverse time. -/
def symm (F : a.Homotopy b) : b.Homotopy a where
  point z := F.point (1-z.1,z.2)
  smooth := F.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  periodic t := F.periodic (1-t)
  start s := by simp [F.finish]
  finish s := by simp [F.start]

/-- Concatenate two smooth families, slowing to rest at the joining time. -/
noncomputable def trans (F : a.Homotopy b) (G : b.Homotopy c) : a.Homotopy c where
  point z := F.point (smoothTransition (2*z.1),z.2) +
    G.point (smoothTransition (2*z.1-1),z.2) - b.point z.2
  smooth := ((F.smooth.comp ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
    contDiff_snd)).add (G.smooth.comp ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd))).sub
    (b.smooth.comp contDiff_snd)
  periodic t := ((F.periodic (smoothTransition (2*t))).add (G.periodic (smoothTransition (2*t-1)))).sub b.periodic
  start s := by simp [F.start,G.start,smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  finish s := by norm_num [F.finish,G.finish,smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

theorem trans_point_left (F : a.Homotopy b) (G : b.Homotopy c) {t : ℝ} (ht : t ≤ 1/2) (s : ℝ) :
    (F.trans G).point (t,s) = F.point (smoothTransition (2*t),s) := by
  simp [trans,smoothTransition.zero_of_nonpos (by linarith : 2*t-1 ≤ 0),G.start]

theorem trans_point_right (F : a.Homotopy b) (G : b.Homotopy c) {t : ℝ} (ht : 1/2 ≤ t) (s : ℝ) :
    (F.trans G).point (t,s) = G.point (smoothTransition (2*t-1),s) := by
  simp [trans,smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*t),F.finish]

end Homotopy

/-- Link homotopy of an ordered pair: at every time the two images are disjoint. -/
def LinkHomotopic (a b c d : PeriodicSpaceCurve) : Prop :=
  ∃ (F : a.Homotopy c) (G : b.Homotopy d), ∀ t ∈ Icc (0 : ℝ) 1,
    Disjoint (range fun s ↦ F.point (t,s)) (range fun s ↦ G.point (t,s))

namespace LinkHomotopic

variable {a b c d e f : PeriodicSpaceCurve}

theorem refl (h : Disjoint (range a.point) (range b.point)) : LinkHomotopic a b a b :=
  ⟨Homotopy.refl a,Homotopy.refl b,fun _ _ ↦ h⟩

theorem symm (h : LinkHomotopic a b c d) : LinkHomotopic c d a b := by
  obtain ⟨F,G,disj⟩ := h
  exact ⟨F.symm,G.symm,fun t ht ↦ disj (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩⟩

theorem trans (h : LinkHomotopic a b c d) (k : LinkHomotopic c d e f) : LinkHomotopic a b e f := by
  obtain ⟨F,G,disj⟩ := h
  obtain ⟨U,V,disj'⟩ := k
  refine ⟨F.trans U,G.trans V,fun t _ ↦ ?_⟩
  rcases le_total t (1/2) with ht | ht
  · simpa only [Homotopy.trans_point_left _ _ ht] using
      (show Disjoint (range fun s ↦ F.point (smoothTransition (2*t),s))
        (range fun s ↦ G.point (smoothTransition (2*t),s)) from
          disj _ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)
  · simpa only [Homotopy.trans_point_right _ _ ht] using
      (show Disjoint (range fun s ↦ U.point (smoothTransition (2*t-1),s))
        (range fun s ↦ V.point (smoothTransition (2*t-1),s)) from
          disj' _ ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)

/-- Ambient transport is a link homotopy of the ordered curves. -/
theorem map (h : Disjoint (range a.point) (range b.point)) (J : SpaceIsotopy) :
    LinkHomotopic a b (a.map J) (b.map J) := by
  let H (c : PeriodicSpaceCurve) : c.Homotopy (c.map J) := {
    point z := J.forward (z.1,c.point z.2)
    smooth := J.smooth.comp (contDiff_fst.prodMk (c.smooth.comp contDiff_snd))
    periodic t s := congrArg (fun x ↦ J.forward (t,x)) (c.periodic s)
    start s := J.start _
    finish _ := rfl }
  refine ⟨H a,H b,fun t ht ↦ disjoint_left.mpr ?_⟩
  rintro _ ⟨s,rfl⟩ ⟨u,he⟩
  have inv : LeftInverse (fun p ↦ J.backward (t,p)) (fun p ↦ J.forward (t,p)) := J.left_inv t ht
  exact disjoint_left.mp h (mem_range_self s) ⟨u,inv.injective he⟩

theorem swap (h : LinkHomotopic a b c d) : LinkHomotopic b a d c := by
  obtain ⟨F,G,sep⟩ := h
  exact ⟨G,F,fun t ht ↦ (sep t ht).symm⟩

theorem gaussLinkingIntegral_eq (h : LinkHomotopic a b c d)
    (h₀ : Disjoint (range a.point) (range b.point)) (h₁ : Disjoint (range c.point) (range d.point)) :
    a.gaussLinkingIntegral b h₀ = c.gaussLinkingIntegral d h₁ := by
  obtain ⟨F,G,sep⟩ := h
  have start {u v : PeriodicSpaceCurve} (H : u.Homotopy v) :
      slice H.point H.smooth H.periodic 0 = u := PeriodicSpaceCurve.ext (funext H.start)
  have finish {u v : PeriodicSpaceCurve} (H : u.Homotopy v) :
      slice H.point H.smooth H.periodic 1 = v := PeriodicSpaceCurve.ext (funext H.finish)
  simpa only [start,finish] using
    (gaussLinkingIntegral_eq_of_homotopy F.point G.point F.smooth G.smooth F.periodic G.periodic sep).symm

theorem signed_sum_eq (h : LinkHomotopic a b c d) {S T : Finset (Fin 2 → ℝ)}
    (hS : a.RegularOvercrossings b S) (hT : c.RegularOvercrossings d T) :
    (∑ x ∈ S, if 0 < a.crossingArea b x then (1 : ℤ) else -1) =
      ∑ x ∈ T, if 0 < c.crossingArea d x then 1 else -1 := by
  obtain ⟨F,G,sep⟩ := h
  have start {u v : PeriodicSpaceCurve} (H : u.Homotopy v) :
      slice H.point H.smooth H.periodic 0 = u := PeriodicSpaceCurve.ext (funext H.start)
  have finish {u v : PeriodicSpaceCurve} (H : u.Homotopy v) :
      slice H.point H.smooth H.periodic 1 = v := PeriodicSpaceCurve.ext (funext H.finish)
  rw [← start F,← start G] at hS
  rw [← finish F,← finish G] at hT
  simpa only [start,finish] using
    (signed_overcrossing_sum_eq_of_homotopy F.point G.point F.smooth G.smooth F.periodic G.periodic sep hS hT).symm

end LinkHomotopic

/-- A disjoint pair has linking number n if a regular drawing in its link
homotopy class has overpass-first signed count n. -/
def HasLinkingNumber (a b : PeriodicSpaceCurve) (n : ℤ) : Prop :=
  ∃ (c d : PeriodicSpaceCurve) (S : Finset (Fin 2 → ℝ)), LinkHomotopic a b c d ∧
    c.RegularOvercrossings d S ∧ (∑ x ∈ S, if 0 < c.crossingArea d x then (1 : ℤ) else -1) = n

theorem HasLinkingNumber.unique {a b : PeriodicSpaceCurve} {m n : ℤ}
    (h : a.HasLinkingNumber b m) (k : a.HasLinkingNumber b n) : m = n := by
  obtain ⟨_,_,_,p,r,rfl⟩ := h
  obtain ⟨_,_,_,q,s,rfl⟩ := k
  exact (p.symm.trans q).signed_sum_eq r s

theorem LinkHomotopic.hasLinkingNumber_iff {a b c d : PeriodicSpaceCurve} (h : LinkHomotopic a b c d)
    (n : ℤ) : a.HasLinkingNumber b n ↔ c.HasLinkingNumber d n := by
  constructor
  · rintro ⟨u,v,S,q,r,sum⟩
    exact ⟨u,v,S,h.symm.trans q,r,sum⟩
  · rintro ⟨u,v,S,p,r,sum⟩
    exact ⟨u,v,S,h.trans p,r,sum⟩

end Turaev94.KirbyCalculus.PeriodicSpaceCurve
