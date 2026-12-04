/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
public import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Connected

/-!
# Finite assembly of regular and elementary intervals in I.4

Only regular times carry sliced words. At an exceptional time, the words immediately
below and above it are compared to the two sides of one elementary move. Extending
by the lower word at that instant gives a neighborhood cover of the closed time
interval. For a movie already subdivided at regular samples, one equivalence per
closed subinterval suffices, including when positive-height coupons overlap in between.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set Filter CategoryTheory
open scoped unitInterval Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {mode : Bool}

/-- Assemble equivalences between successive sliced representatives at a finite list
of regular times. Each sample can use its own surface, projection and slicing. -/
theorem wordEquiv_of_discrete_slicings {N : ℕ} {G : Fin (N+1) → ColoredRibbonSurface C s t}
    {D : ∀ i, StandardProjection (G i)} (d : ∀ i, (D i).SlicedProjection)
    (step : ∀ i : Fin N, WordEquiv mode (d i.castSucc).readWord (d i.succ).readWord) :
    WordEquiv mode (d 0).readWord (d (Fin.last N)).readWord := by
  exact Fin.induction (motive := fun i ↦ WordEquiv mode (d 0).readWord (d i).readWord)
    (.refl _) (fun i h ↦ h.trans (step i)) (Fin.last N)

private theorem wordEquiv_endpoints (W : unitInterval → RibbonWord s t)
    (localMove : ∀ x, ∀ᶠ y in 𝓝 x, WordEquiv mode (W x) (W y)) :
    WordEquiv mode (W 0) (W 1) := by
  let U (x : unitInterval) := interior {y | WordEquiv mode (W x) (W y)}
  have cover : univ ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (localMove x)⟩
  obtain ⟨τ, start, mono, ⟨n, finish⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun x ↦ isOpen_interior (s := {y | WordEquiv mode (W x) (W y)})) cover
  have step (j : ℕ) : WordEquiv mode (W (τ j)) (W (τ (j+1))) := by
    obtain ⟨x, hx⟩ := sub j
    have h := mono (Nat.le_succ j)
    have left : WordEquiv mode (W x) (W (τ j)) := interior_subset (hx (left_mem_Icc.mpr h))
    have right : WordEquiv mode (W x) (W (τ (j+1))) := interior_subset (hx (right_mem_Icc.mpr h))
    exact left.symm.trans right
  have chain (j : ℕ) : WordEquiv mode (W (τ 0)) (W (τ j)) := by
    induction j with
    | zero => exact .refl _
    | succ j ih => exact ih.trans (step j)
  simpa only [start, finish n le_rfl] using chain n

/-- Compose an event-free word on each regular interval and the elementary equivalence
at each exceptional time. The intermediate singular pictures require no slicing. -/
theorem wordEquiv_of_finite_transitions (singular : Finset unitInterval)
    (start : 0 ∉ singular) (finish : 1 ∉ singular)
    (W : (x : unitInterval) → x ∉ singular → RibbonWord s t)
    (regular : ∀ x (hx : x ∉ singular), ∀ᶠ y in 𝓝 x, ∀ hy, W x hx = W y hy)
    (transition : ∀ x ∈ singular, ∃ A B : RibbonWord s t, WordEquiv mode A B ∧
      ∀ᶠ y in 𝓝 x, ∀ hy, (y < x → WordEquiv mode A (W y hy)) ∧ (x < y → WordEquiv mode B (W y hy))) :
    WordEquiv mode (W 0 start) (W 1 finish) := by
  classical
  choose A B move near using transition
  let F (x : unitInterval) := if hx : x ∈ singular then A x hx else W x hx
  have localMove (x : unitInterval) : ∀ᶠ y in 𝓝 x, WordEquiv mode (F x) (F y) := by
    by_cases hx : x ∈ singular
    · have clean : ∀ᶠ y in 𝓝 x, y ∉ singular.erase x :=
        (singular.erase x).finite_toSet.isClosed.compl_mem_nhds (Finset.notMem_erase x singular)
      filter_upwards [clean, near x hx] with y hy hn
      by_cases eq : y = x
      · subst y; exact .refl _
      have good : y ∉ singular := fun h ↦ hy (Finset.mem_erase_of_ne_of_mem eq h)
      simp only [F, dite_eq_left hx, dite_eq_right good]
      rcases lt_or_gt_of_ne eq with h | h
      · exact (hn good).1 h
      · exact (move x hx).trans ((hn good).2 h)
    · have clean : ∀ᶠ y in 𝓝 x, y ∉ singular := singular.finite_toSet.isClosed.compl_mem_nhds hx
      filter_upwards [clean, regular x hx] with y hy eq
      simp only [F, dite_eq_right hx, dite_eq_right hy]
      exact eq hy ▸ WordEquiv.refl _
  simpa only [F, dite_eq_right start, dite_eq_right finish] using wordEquiv_endpoints F localMove

/-- Graphs and projections may vary at all regular times. A tangle endpoint rules out
coupon relations in the assembled derivation. -/
theorem wordEquiv_false_of_finite_transitions {K : ColoredRibbonTangle C s t}
    {P : StandardProjection K.val} (d : P.SlicedProjection)
    {H : ColoredRibbonSurface C s t} {Q : StandardProjection H} (e : Q.SlicedProjection)
    (singular : Finset unitInterval) (start : 0 ∉ singular) (finish : 1 ∉ singular)
    (W : (x : unitInterval) → x ∉ singular → RibbonWord s t)
    (hd : W 0 start = d.readWord) (he : W 1 finish = e.readWord)
    (regular : ∀ x (hx : x ∉ singular), ∀ᶠ y in 𝓝 x, ∀ hy, W x hx = W y hy)
    (transition : ∀ x ∈ singular, ∃ A B : RibbonWord s t, WordEquiv true A B ∧
      ∀ᶠ y in 𝓝 x, ∀ hy, (y < x → WordEquiv true A (W y hy)) ∧ (x < y → WordEquiv true B (W y hy))) :
    WordEquiv false d.readWord e.readWord := by
  have h := wordEquiv_of_finite_transitions singular start finish W regular transition
  rw [hd, he] at h
  exact h.false_of_couponFree d.couponFree_readWord

/-- The overlap persists on a neighborhood even when projections are only chosen away
from exceptional times. Both frame heights are strictly positive, including at the
instant at which the tracked lower bases coincide. -/
theorem infinite_coupon_overlap_of_exchange (A B : unitInterval → CouponFrame)
    (ha₀ : Continuous fun x ↦ (A x).bottom) (ha₁ : Continuous fun x ↦ (A x).top)
    (hb₀ : Continuous fun x ↦ (B x).bottom) (hb₁ : Continuous fun x ↦ (B x).top)
    (start : (A 0).top < (B 0).bottom) (finish : (B 1).top < (A 1).bottom) :
    {x | (A x).bottom < (B x).top ∧ (B x).bottom < (A x).top}.Infinite := by
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ ha₀ hb₀
    ((A 0).height_pos.trans start).le ((B 1).height_pos.trans finish).le
  have hab : (A x).bottom < (B x).top := hx.symm ▸ (B x).height_pos
  have hba : (B x).bottom < (A x).top := hx ▸ (A x).height_pos
  apply infinite_of_mem_nhds x
  exact (ha₀.continuousAt.eventually_lt hb₁.continuousAt hab).and
    (hb₀.continuousAt.eventually_lt ha₁.continuousAt hba)

private theorem not_isGeneric_of_overlap {G : ColoredRibbonSurface C s t} (D : StandardProjection G)
    {a b : Fin G.surface.coupons} (h : a ≠ b)
    (h₁ : (D.frame a).bottom < (D.frame b).top) (h₂ : (D.frame b).bottom < (D.frame a).top) :
    ¬ D.IsGeneric := by
  intro gen
  have ne : Event.coupon (G := G) a ≠ .coupon b := fun e ↦ h (Event.coupon.inj e)
  rcases gen.isolated (.coupon a) (.coupon b) trivial trivial ne with left | right
  · exact h₂.asymm left
  · exact h₁.asymm right

/-- In any proposed family of sliced representatives away from finitely many times,
continuously tracked flat coupons exchanging heights force a failure of genericity
at a time outside that finite set. No projection at an exceptional time is needed. -/
theorem exists_not_isGeneric_outside_finset_of_coupon_exchange
    (singular : Finset unitInterval) (A B : unitInterval → CouponFrame)
    (ha₀ : Continuous fun x ↦ (A x).bottom) (ha₁ : Continuous fun x ↦ (A x).top)
    (hb₀ : Continuous fun x ↦ (B x).bottom) (hb₁ : Continuous fun x ↦ (B x).top)
    (start : (A 0).top < (B 0).bottom) (finish : (B 1).top < (A 1).bottom)
    {G : (x : unitInterval) → x ∉ singular → ColoredRibbonSurface C s t}
    (D : ∀ x hx, StandardProjection (G x hx))
    (a b : ∀ x hx, Fin (G x hx).surface.coupons) (distinct : ∀ x hx, a x hx ≠ b x hx)
    (fA : ∀ x hx, (D x hx).frame (a x hx) = A x) (fB : ∀ x hx, (D x hx).frame (b x hx) = B x) :
    ∃ x, ∃ hx : x ∉ singular, ¬ (D x hx).IsGeneric := by
  obtain ⟨x, hover, hx⟩ :=
    (infinite_coupon_overlap_of_exchange A B ha₀ ha₁ hb₀ hb₁ start finish).exists_notMem_finset singular
  obtain ⟨left,right⟩ := hover
  exact ⟨x, hx, not_isGeneric_of_overlap (D x hx) (distinct x hx)
    (by rw [fA, fB]; exact left) (by rw [fB, fA]; exact right)⟩

/-- Exchanging the vertical order of two tracked coupons through flat rectangles
of positive height produces a whole neighborhood of times without a generic slicing. -/
theorem infinite_not_isGeneric_of_coupon_exchange {G : unitInterval → ColoredRibbonSurface C s t}
    (D : ∀ x, StandardProjection (G x)) (a b : ∀ x, Fin (G x).surface.coupons)
    (distinct : ∀ x, a x ≠ b x)
    (ha₀ : Continuous fun x ↦ ((D x).frame (a x)).bottom)
    (ha₁ : Continuous fun x ↦ ((D x).frame (a x)).top)
    (hb₀ : Continuous fun x ↦ ((D x).frame (b x)).bottom)
    (hb₁ : Continuous fun x ↦ ((D x).frame (b x)).top)
    (start : ((D 0).frame (a 0)).top < ((D 0).frame (b 0)).bottom)
    (finish : ((D 1).frame (b 1)).top < ((D 1).frame (a 1)).bottom) :
    {x | ¬ (D x).IsGeneric}.Infinite := by
  have overlap := infinite_coupon_overlap_of_exchange (fun x ↦ (D x).frame (a x))
    (fun x ↦ (D x).frame (b x)) ha₀ ha₁ hb₀ hb₁ start finish
  refine Set.Infinite.mono ?_ overlap
  intro x hx
  exact not_isGeneric_of_overlap (D x) (distinct x) hx.1 hx.2

end Turaev94.RibbonGraphs.StandardProjection
