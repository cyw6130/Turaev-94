/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.SnakeProjection
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The two singular fibers of the snake

The lower fiber consists of a minimum and an ordinary upward-in-height
branch. The upper fiber has the same description with a maximum. Reflection
exchanges the sides of the ordinary branch at both fibers.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Snake

open CategoryTheory Set StandardProjection Filter
open scoped Topology ContDiff

noncomputable section

theorem localTime_embedTime (z : ℝ) : localTime (embedTime z) = z := by unfold localTime embedTime; ring

theorem embedTime_localTime (z : ℝ) : embedTime (localTime z) = z := by unfold localTime embedTime; ring

theorem embedTime_strictMono : StrictMono embedTime := by intro x y h; unfold embedTime; linarith

theorem embedTime_mem {t : ℝ} (ht : t ∈ Icc 0 1) : embedTime t ∈ Ioo 0 1 := by
  constructor <;> unfold embedTime <;> linarith [ht.1,ht.2]

variable {R : ℝ} (L : Curl.Levels R)
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] (a : SignedColor C)

def criticalTime : Base → ℝ
  | .bottom => 1-L.peak
  | .top => L.peak

def ordinaryTime : Base → ℝ
  | .bottom => L.ordinary
  | .top => 1-L.ordinary

theorem criticalTime_mem (e : Base) : criticalTime L e ∈ Ioo 0 1 := by
  cases e <;> constructor <;> dsimp [criticalTime] <;> linarith [L.peak_mem.1,L.peak_mem.2]

theorem ordinaryTime_mem (e : Base) : ordinaryTime L e ∈ Icc 0 1 := by
  cases e <;> constructor <;> dsimp [ordinaryTime] <;> linarith [L.ordinary_dom.1,L.ordinary_dom.2]

def critical (e : Base) := point R a (embedTime (criticalTime L e))
  (Ioo_subset_Icc_self (embedTime_mem (Ioo_subset_Icc_self (criticalTime_mem L e))))

def ordinary (e : Base) := point R a (embedTime (ordinaryTime L e))
  (Ioo_subset_Icc_self (embedTime_mem (ordinaryTime_mem L e)))

theorem critical_deriv (e : Base) : deriv (coreHeight R) (embedTime (criticalTime L e)) = 0 := by
  rw [deriv_coreHeight,localTime_embedTime]
  cases e
  exacts [L.valley_zero,L.peak_zero]

theorem ordinary_deriv (e : Base) : 0 < deriv (coreHeight R) (embedTime (ordinaryTime L e)) := by
  rw [deriv_coreHeight,localTime_embedTime]
  cases e
  · exact L.bottom_pos _ ⟨L.ordinary_dom.1,L.ordinary_mem.2.trans L.cross_mem.2⟩
  · exact L.top_pos _ ⟨by dsimp [ordinaryTime]; linarith [L.ordinary_mem.2,L.cross_mem.2],
      by dsimp [ordinaryTime]; linarith [L.ordinary_dom.1]⟩

private theorem deriv_coreZ_outside (R : ℝ) {z : ℝ} (h : z < 0 ∨ 1 < z) : deriv (Curl.coreZ R) z = 1 := by
  have he : Curl.coreZ R =ᶠ[𝓝 z] id := by
    rcases h with h|h
    · filter_upwards [Iio_mem_nhds h] with x hx using coreZ_outside _ _ (.inl hx.le)
    · filter_upwards [Ioi_mem_nhds h] with x hx using coreZ_outside _ _ (.inr hx.le)
  exact he.deriv_eq.trans (hasDerivAt_id z).deriv

theorem eq_critical_of_deriv_eq_zero {z : ℝ} (h : deriv (coreHeight R) z = 0) :
    z = embedTime (criticalTime L .bottom) ∨ z = embedTime (criticalTime L .top) := by
  rw [deriv_coreHeight] at h
  let t := localTime z
  change deriv (Curl.coreZ R) t = 0 at h
  have ht : t ∈ Icc 0 1 := by
    by_contra he
    have g : t < 0 ∨ 1 < t := by simpa only [mem_Icc,not_and_or,not_le] using he
    exact one_ne_zero ((deriv_coreZ_outside R g).symm.trans h)
  rcases lt_trichotomy t L.peak with e|e|e
  · exact ((L.bottom_pos _ ⟨ht.1,e⟩).ne' h).elim
  · exact .inr ((embedTime_localTime z).symm.trans (congrArg embedTime e))
  rcases lt_trichotomy t (1-L.peak) with g|g|g
  · exact ((L.middle_neg _ ⟨e,g⟩).ne h).elim
  · exact .inl ((embedTime_localTime z).symm.trans (congrArg embedTime g))
  · exact ((L.top_pos _ ⟨g,ht.2⟩).ne' h).elim

theorem deriv_deriv_coreHeight (z : ℝ) :
    deriv (deriv (coreHeight R)) z = deriv (deriv (Curl.coreZ R)) (localTime z) * 32 := by
  rw [funext (deriv_coreHeight R)]
  have ht : HasDerivAt localTime 32 z :=
    (mul_one (32 : ℝ)) ▸ (((hasDerivAt_id z).sub_const (1/2)).const_mul 32)
  exact (((Curl.smooth_coreZ R).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).differentiable_deriv_two _).hasDerivAt.comp z ht |>.deriv

theorem low_min : IsLocalMin (coreHeight R) (embedTime (criticalTime L .bottom)) := by
  apply isLocalMin_of_deriv_deriv_pos _ (critical_deriv L .bottom) (smooth_coreHeight R).continuous.continuousAt
  rw [deriv_deriv_coreHeight,localTime_embedTime]
  exact mul_pos L.valley_second (by norm_num)

theorem high_max : IsLocalMax (coreHeight R) (embedTime (criticalTime L .top)) := by
  apply isLocalMax_of_deriv_deriv_neg _ (critical_deriv L .top) (smooth_coreHeight R).continuous.continuousAt
  rw [deriv_deriv_coreHeight,localTime_embedTime]
  exact mul_neg_of_neg_of_pos L.peak_second (by norm_num)

theorem occurs_minimum_iff (p : (tangle R a).val.surface.CorePoint) :
    (Event.minimum p).Occurs ↔ p = critical L a .bottom := by
  obtain ⟨z,hz,rfl⟩ := point_eta R a p
  change (z ∈ Ioo 0 1 ∧ IsLocalMin ((tangle R a).val.surface.heightFunction (.inl (0 : Fin 1))) z) ↔ _
  rw [heightFunction]
  constructor
  · rintro ⟨_,h⟩
    obtain e|e := eq_critical_of_deriv_eq_zero L h.deriv_eq_zero
    · subst z; rfl
    · subst z
      have max := high_max L
      have he : coreHeight R =ᶠ[𝓝 (embedTime (criticalTime L .top))] (fun _ ↦ coreHeight R (embedTime (criticalTime L .top))) := by
        filter_upwards [h,max] with y hy hy' using hy'.antisymm hy
      have dz := he.deriv.deriv_eq
      simp only [deriv_const',deriv_const,deriv_deriv_coreHeight,localTime_embedTime] at dz
      exact ((mul_neg_of_neg_of_pos L.peak_second (by norm_num : (0:ℝ) < 32)).ne dz).elim
  · intro he
    have e := congrArg (fun q : (tangle R a).val.surface.CorePoint ↦ q.2.val) he
    change z = embedTime (criticalTime L .bottom) at e
    rw [e]
    exact ⟨embedTime_mem (Ioo_subset_Icc_self (criticalTime_mem L _)),low_min L⟩

theorem occurs_maximum_iff (p : (tangle R a).val.surface.CorePoint) :
    (Event.maximum p).Occurs ↔ p = critical L a .top := by
  obtain ⟨z,hz,rfl⟩ := point_eta R a p
  change (z ∈ Ioo 0 1 ∧ IsLocalMax ((tangle R a).val.surface.heightFunction (.inl (0 : Fin 1))) z) ↔ _
  rw [heightFunction]
  constructor
  · rintro ⟨_,h⟩
    obtain e|e := eq_critical_of_deriv_eq_zero L h.deriv_eq_zero
    · subst z
      have m := low_min L
      have he : coreHeight R =ᶠ[𝓝 (embedTime (criticalTime L .bottom))] (fun _ ↦ coreHeight R (embedTime (criticalTime L .bottom))) := by
        filter_upwards [h,m] with y hy hy' using hy.antisymm hy'
      have dz := he.deriv.deriv_eq
      simp only [deriv_const',deriv_const,deriv_deriv_coreHeight,localTime_embedTime] at dz
      exact ((mul_pos L.valley_second (by norm_num : (0:ℝ) < 32)).ne' dz).elim
    · subst z; rfl
  · intro he
    have e := congrArg (fun q : (tangle R a).val.surface.CorePoint ↦ q.2.val) he
    change z = embedTime (criticalTime L .top) at e
    rw [e]
    exact ⟨embedTime_mem (Ioo_subset_Icc_self (criticalTime_mem L _)),high_max L⟩

def feature : Base → LocalFeature (tangle R a).val
  | .bottom => .minimum _ ((occurs_minimum_iff L a _).mpr rfl)
  | .top => .maximum _ ((occurs_maximum_iff L a _).mpr rfl)

theorem occurs_iff (e : Event (tangle R a).val) : e.Occurs ↔ ∃ b, e = (feature L a b).event := by
  constructor
  · intro h
    cases e with
    | crossing _ _ => exact (no_crossing R a _ _ h).elim
    | coupon q => exact q.elim0
    | minimum p => exact ⟨.bottom,congrArg Event.minimum ((occurs_minimum_iff L a _).mp h)⟩
    | maximum p => exact ⟨.top,congrArg Event.maximum ((occurs_maximum_iff L a _).mp h)⟩
  · rintro ⟨b,rfl⟩
    exact (feature L a b).occurs

def eventHeight (b : Base) := embedTime (Curl.coreZ R (criticalTime L b))

theorem event_heights (b : Base) :
    (feature L a b).event.lower (projection R a) = eventHeight L b ∧
      (feature L a b).event.upper (projection R a) = eventHeight L b := by
  have h := congrArg Prod.snd (projectedCore R a (embedTime (criticalTime L b)))
  rw [coreHeight_eq,localTime_embedTime] at h
  cases b <;> exact ⟨h,h⟩

theorem ordered : eventHeight L .bottom < eventHeight L .top :=
  embedTime_strictMono (L.valley_below_half.trans L.peak_above_half)

include L in
theorem generic : (projection R a).IsGeneric where
  finite := by
    apply (Set.toFinite ({(feature L a .bottom).event,(feature L a .top).event} : Set _)).subset
    rintro e he
    obtain ⟨b,rfl⟩ := (occurs_iff L a e).mp he
    cases b <;> simp
  isolated e f he hf hne := by
    obtain ⟨b,rfl⟩ := (occurs_iff L a e).mp he
    obtain ⟨c,rfl⟩ := (occurs_iff L a f).mp hf
    rw [(event_heights L a b).2,(event_heights L a c).1,(event_heights L a c).2,(event_heights L a b).1]
    cases b <;> cases c <;> first | exact (hne rfl).elim | exact .inl (ordered L) | exact .inr (ordered L)
  critical_extremum p h := by
    obtain ⟨z,hz,rfl⟩ := point_eta R a p
    rw [tangent] at h
    obtain e|e := eq_critical_of_deriv_eq_zero L h
    · exact .inl ((occurs_minimum_iff L a _).mpr (by subst z; rfl))
    · exact .inr ((occurs_maximum_iff L a _).mpr (by subst z; rfl))
  min_nondegenerate p h := by
    obtain rfl := (occurs_minimum_iff L a p).mp h
    change 0 < deriv (deriv ((tangle R a).val.surface.heightFunction (.inl (0 : Fin 1)))) (embedTime (criticalTime L .bottom))
    rw [heightFunction,deriv_deriv_coreHeight,localTime_embedTime]
    exact mul_pos L.valley_second (by norm_num)
  max_nondegenerate p h := by
    obtain rfl := (occurs_maximum_iff L a p).mp h
    change deriv (deriv ((tangle R a).val.surface.heightFunction (.inl (0 : Fin 1)))) (embedTime (criticalTime L .top)) < 0
    rw [heightFunction,deriv_deriv_coreHeight,localTime_embedTime]
    exact mul_neg_of_neg_of_pos L.peak_second (by norm_num)

end

end Turaev94.RibbonGraphs.Snake
