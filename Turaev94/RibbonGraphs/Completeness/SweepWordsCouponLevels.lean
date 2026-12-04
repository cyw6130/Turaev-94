/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Turaev94.RibbonGraphs.Completeness.TransitionAssembly

/-!
# Passing the height range of a fixed coupon

The minimum height of a band varies continuously in any continuous core
movie. When it crosses a fixed coupon's vertical interval while its two
ends stay above the frame, an interior minimum and the coupon occupy
overlapping event levels throughout an open set of times.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set CategoryTheory
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- For every finite set of exceptional times, there is another time when a
band minimum obstructs a generic projection with the prescribed fixed frame.
The curve may change its number of critical points during the movie. -/
theorem exists_not_isGeneric_of_minimum_passing_coupon (F : CouponFrame)
    (h : unitInterval → ℝ → ℝ) (continuous : Continuous (Function.uncurry h))
    (ends : ∀ x, F.top ≤ h x 0 ∧ F.top ≤ h x 1)
    (start : sInf (h 0 '' Icc 0 1) < F.bottom) (finish : F.top < sInf (h 1 '' Icc 0 1))
    (singular : Finset unitInterval)
    {G : (x : unitInterval) → x ∉ singular → ColoredRibbonSurface C s t}
    (D : ∀ x hx, StandardProjection (G x hx))
    (q : ∀ x hx, Fin (G x hx).surface.coupons) (b : ∀ x hx, Fin (G x hx).surface.bands)
    (fixed : ∀ x hx, (D x hx).frame (q x hx) = F)
    (height : ∀ x hx, EqOn ((G x hx).surface.heightFunction (.inl (b x hx))) (h x) (Icc 0 1)) :
    ∃ x, ∃ hx : x ∉ singular, ¬ (D x hx).IsGeneric := by
  let level (x : unitInterval) := sInf (h x '' Icc 0 1)
  have cont : Continuous level := isCompact_Icc.continuous_sInf continuous
  obtain ⟨τ,hτ⟩ := intermediate_value_univ 0 1 cont (show (F.bottom + F.top)/2 ∈
      Icc (level 0) (level 1) from by
    change level 0 < F.bottom at start
    change F.top < level 1 at finish
    constructor <;> linarith only [F.height_pos,start,finish])
  have inside : level τ ∈ Ioo F.bottom F.top := by
    rw [hτ]
    constructor <;> linarith only [F.height_pos]
  have many : {x | level x ∈ Ioo F.bottom F.top}.Infinite :=
    infinite_of_mem_nhds τ (cont.continuousAt (isOpen_Ioo.mem_nhds inside))
  obtain ⟨x,hit,hx⟩ := many.exists_notMem_finset singular
  obtain ⟨u,hu,low,least⟩ := isCompact_Icc.exists_sInf_image_eq_and_le
    (nonempty_Icc.mpr zero_le_one) (continuous.comp (Continuous.prodMk_right x)).continuousOn
  change level x = h x u at low
  change level x ∈ Ioo F.bottom F.top at hit
  rw [low] at hit
  have inner : u ∈ Ioo 0 1 := by
    refine ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩ <;> rintro rfl
    · exact hit.2.not_ge (ends x).1
    · exact hit.2.not_ge (ends x).2
  let p : (G x hx).surface.CorePoint := ⟨.inl (b x hx),u,hu⟩
  have minOn : IsMinOn ((G x hx).surface.heightFunction (.inl (b x hx))) (Icc 0 1) u := by
    apply isMinOn_iff.mpr
    intro v hv
    rw [height x hx hu, height x hx hv]
    exact least v hv
  have occurs : (Event.minimum p).Occurs := ⟨inner,minOn.isLocalMin (Icc_mem_nhds inner.1 inner.2)⟩
  refine ⟨x,hx,fun generic ↦ ?_⟩
  have conflict := generic.isolated (.minimum p) (.coupon (q x hx)) occurs trivial (by intro e; cases e)
  change (G x hx).surface.heightFunction (.inl (b x hx)) u < ((D x hx).frame (q x hx)).bottom ∨
    ((D x hx).frame (q x hx)).top < (G x hx).surface.heightFunction (.inl (b x hx)) u at conflict
  rw [fixed, height x hx hu] at conflict
  exact conflict.elim hit.1.asymm hit.2.asymm

end Turaev94.RibbonGraphs.StandardProjection
