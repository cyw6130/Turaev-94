/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelCores

/-!
# The crossing fibers of the coupon slide

At a crossing the passing strand and exactly one comb tooth have the same
abscissa. The remaining teeth of that comb are the ordinary branches, with
horizontal order given by their slot indices.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set CategoryTheory StandardProjection

abbrev Slots (k l : ℕ) (early : Bool) := Fin (if early then k else l)

def tooth {k l : ℕ} : (b : Bool) → Slots k l b → BandIndex k l
  | true, i => some (.inl i)
  | false, j => some (.inr j)

def level (k l : ℕ) : (b : Bool) → Slots k l b → ℝ
  | true, i => crossingHeight (k+1) l true i.succ
  | false, j => crossingHeight (k+1) l false j

def slotX {k l : ℕ} (early : Bool) (i : Slots k l early) : ℝ :=
  i.val + (if early then 2 else 1)

theorem level_strictMono (k l : ℕ) (early : Bool) : StrictMono (level k l early) := by
  cases early with
  | true => exact (crossingHeight_strictMono (k+1) l true).comp (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
  | false => exact crossingHeight_strictMono (k+1) l false

theorem slotX_strictMono (k l : ℕ) (early : Bool) : StrictMono (@slotX k l early) := by
  intro i j h
  exact add_lt_add_left (show (i.val : ℝ) < j.val by exact_mod_cast h) _

theorem level_mem (k l : ℕ) (early : Bool) (i : Slots k l early) :
    level k l early i ∈ (if early then Ioo (1/12 : ℝ) (1/4) else Ioo (3/4) (11/12)) := by
  cases early with
  | true => exact (crossingHeight_geometry (k+1) l true i.succ .pos).1
  | false => exact (crossingHeight_geometry (k+1) l false i .pos).1

private theorem level_middle (k l : ℕ) (early : Bool) (i : Slots k l early) :
    level k l early i ∈ Ioo (1/12 : ℝ) (11/12) := by
  have h := level_mem k l early i
  cases early
  · change _ ∈ Ioo (3/4 : ℝ) (11/12) at h
    exact ⟨by linarith [h.1], h.2⟩
  · change _ ∈ Ioo (1/12 : ℝ) (1/4) at h
    exact ⟨h.1, by linarith [h.2]⟩

theorem pass_at_level (k l : ℕ) (early : Bool) (i : Slots k l early) (sign : CrossingSign) :
    let z := level k l early i
    1 + passOffset k l early z = slotX early i ∧ depth sign z = lane sign ∧
      0 < deriv (passOffset k l early) z := by
  let z := level k l early i
  have mid := level_middle k l early i
  have close : passOffset k l early =ᶠ[nhds z] horizontal (k+1) l early := by
    filter_upwards [Ioo_mem_nhds mid.1 mid.2] with x hx
    exact add_eq_left.mpr (collarOffset_middle k l ⟨hx.1.le,hx.2.le⟩)
  dsimp only
  change 1 + passOffset k l early z = _ ∧ _ ∧ _
  rw [close.eq_of_nhds, close.deriv_eq]
  cases early with
  | true =>
    have h := crossingHeight_geometry (k+1) l true i.succ sign
    refine ⟨?_, h.2⟩
    change 1 + horizontal (k+1) l true (crossingHeight _ _ _ _) = _
    rw [horizontal_crossingHeight]
    simp [slotX, Nat.cast_succ]; ring
  | false =>
    have h := crossingHeight_geometry (k+1) l false i sign
    refine ⟨?_, h.2⟩
    change 1 + horizontal (k+1) l false (crossingHeight _ _ _ _) = _
    rw [horizontal_crossingHeight]
    simp [slotX,add_comm]

/-- Parameters of the passing core and of every active tooth at this level. -/
def passParam (k l : ℕ) (early : Bool) (i : Slots k l early) : Icc (0:ℝ) 1 :=
  ⟨level k l early i, by
    have m := level_middle k l early i
    exact ⟨by linarith [m.1],by linarith [m.2]⟩⟩

def toothParam (k l : ℕ) (early : Bool) (i : Slots k l early) : Icc (0:ℝ) 1 :=
  ⟨3 * level k l early i - (if early then 0 else 2), by
    have m := level_mem k l early i
    cases early <;> simp only [Bool.false_eq_true, ↓reduceIte] at m ⊢ <;>
      exact ⟨by linarith [m.1],by linarith [m.2]⟩⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (a : SignedColor C) {s t : List (SignedColor C)} (early : Bool) (sign : CrossingSign)
variable (f : boundaryObject s ⟶ boundaryObject t)

abbrev passPoint (i : (Slots s.length t.length early)) : (coloredSurface a s t early sign f).surface.CorePoint :=
  point a early sign f none (passParam _ _ early i)

abbrev toothPoint (i j : (Slots s.length t.length early)) : (coloredSurface a s t early sign f).surface.CorePoint :=
  point a early sign f (tooth early j) (toothParam _ _ early i)

theorem location_passPoint (i : (Slots s.length t.length early)) :
    (coloredSurface a s t early sign f).surface.location (passPoint a early sign f i) = (slotX early i, level _ _ early i) := by
  rw [passPoint,location_point]
  exact Prod.ext (pass_at_level _ _ early i sign).1 rfl

theorem location_toothPoint (i j : (Slots s.length t.length early)) :
    (coloredSurface a s t early sign f).surface.location (toothPoint a early sign f i j) = (slotX early j, level _ _ early i) := by
  rw [toothPoint, location_point]
  cases early <;> simp only [center, picture, tooth, toothParam, slotX, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] <;> ring

theorem depth_passPoint (i : (Slots s.length t.length early)) : (coloredSurface a s t early sign f).surface.depthCoord (passPoint a early sign f i) = lane sign :=
  (depth_point a early sign f ..).trans (pass_at_level _ _ early i sign).2.1

theorem depth_toothPoint (i j : (Slots s.length t.length early)) : (coloredSurface a s t early sign f).surface.depthCoord (toothPoint a early sign f i j) = 0 := by
  rw [toothPoint, depth_point]
  cases early <;> rfl

/-- Every core point over the crossing level is one of the listed core points. -/
theorem fiber_at_level (i : (Slots s.length t.length early)) (p : (coloredSurface a s t early sign f).surface.CorePoint)
    (hz : ((coloredSurface a s t early sign f).surface.location p).2 = level _ _ early i) :
    p = passPoint a early sign f i ∨ ∃ j, p = toothPoint a early sign f i j := by
  obtain ⟨j,u,rfl⟩ := exists_point a early sign f p
  rw [location_point] at hz
  have m := level_mem _ _ early i
  rcases j with _ | (j|j)
  · left
    exact congrArg (point a early sign f none) (Subtype.ext hz)
  · cases early with
    | true =>
      right
      refine ⟨j, congrArg (point a true sign f (some (.inl j))) (Subtype.ext ?_)⟩
      change u.val / 3 = _ at hz
      change u.val = 3 * _ - 0
      linarith
    | false =>
      change u.val / 3 = _ at hz
      change level _ _ false i ∈ Ioo (3/4 : ℝ) (11/12) at m
      linarith [u.property.2,m.1]
  · cases early with
    | true =>
      change 2/3 + u.val / 3 = _ at hz
      change level _ _ true i ∈ Ioo (1/12 : ℝ) (1/4) at m
      linarith [u.property.1,m.2]
    | false =>
      right
      refine ⟨j, congrArg (point a false sign f (some (.inr j))) (Subtype.ext ?_)⟩
      change 2/3 + u.val / 3 = _ at hz
      change u.val = 3 * _ - 2
      linarith

private theorem pass_eq_tooth_location {j : Fin s.length ⊕ Fin t.length} {u v : Icc (0:ℝ) 1}
    (he : (coloredSurface a s t early sign f).surface.location (point a early sign f none u) =
      (coloredSurface a s t early sign f).surface.location (point a early sign f (some j) v)) :
    ∃ i : (Slots s.length t.length early), point a early sign f none u = passPoint a early sign f i ∧
      point a early sign f (some j) v = toothPoint a early sign f i i := by
  simp only [location_point] at he
  have hx := congrArg Prod.fst he
  have hz := congrArg Prod.snd he
  cases j with
  | inl j =>
    change 1 + passOffset _ _ early u.val = j.val + 2 at hx
    change u.val = v.val/3 at hz
    have q := (passOffset_eq_input_iff s.length t.length early j (by linarith [v.property.2] : u.val ≤ 1/3)).mp
      (by rw [Fin.val_succ, Nat.cast_succ]; linarith)
    obtain ⟨rfl,h⟩ := q
    refine ⟨j, congrArg (point a true sign f none) (Subtype.ext h),
      congrArg (point a true sign f (some (.inl j))) (Subtype.ext ?_)⟩
    change v.val = 3 * crossingHeight _ _ true j.succ - 0
    linarith
  | inr j =>
    change 1 + passOffset _ _ early u.val = j.val + 1 at hx
    change u.val = 2/3+v.val/3 at hz
    have q := (passOffset_eq_output_iff s.length t.length early j (by linarith [v.property.1] : 2/3 ≤ u.val)).mp
      (by linarith)
    obtain ⟨rfl,h⟩ := q
    refine ⟨j, congrArg (point a false sign f none) (Subtype.ext h),
      congrArg (point a false sign f (some (.inr j))) (Subtype.ext ?_)⟩
    change v.val = 3 * crossingHeight _ _ false j - 2
    linarith

/-- Each projected coincidence of distinct core points is the pass at a unique tooth
up to exchanging the two branches. -/
theorem crossing_cases {p q : (coloredSurface a s t early sign f).surface.CorePoint} (ne : p ≠ q)
    (eq : (coloredSurface a s t early sign f).surface.location p = (coloredSurface a s t early sign f).surface.location q) :
    ∃ i : (Slots s.length t.length early), (p = passPoint a early sign f i ∧ q = toothPoint a early sign f i i) ∨
      (q = passPoint a early sign f i ∧ p = toothPoint a early sign f i i) := by
  obtain ⟨j,u,rfl⟩ := exists_point a early sign f p
  obtain ⟨k,v,rfl⟩ := exists_point a early sign f q
  rcases j with _|j <;> rcases k with _|k
  · apply (ne (congrArg (point a early sign f none) (Subtype.ext ?_))).elim
    exact congrArg Prod.snd ((location_point a early sign f ..).symm.trans (eq.trans (location_point a early sign f ..)))
  · obtain ⟨i,h⟩ := pass_eq_tooth_location a early sign f eq
    exact ⟨i,.inl h⟩
  · obtain ⟨i,h⟩ := pass_eq_tooth_location a early sign f eq.symm
    exact ⟨i,.inr h⟩
  · apply (ne ((coloredSurface a s t early sign f).surface.coreCurve_injective ?_)).elim
    have hx := congrArg Prod.fst eq
    have hz := congrArg Prod.snd eq
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact hx
    rotate_left
    · exact hz
    change (coloredSurface a s t early sign f).surface.depthCoord _ = (coloredSurface a s t early sign f).surface.depthCoord _
    rw [depth_point,depth_point]
    cases j <;> cases k <;> rfl

end Turaev94.RibbonGraphs.CouponSlide
