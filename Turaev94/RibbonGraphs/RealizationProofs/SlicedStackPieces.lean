/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainPieces
import all Turaev94.RibbonGraphs.CategoryProofs.ChainPieces
import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackBands

/-!
# Directed strips for a sliced stack

Compress the normalized bands and orient their parameters along the directed
cores. The charts match across every joining slot. The old parameter and the
compressed core height are retained even in the collar transition.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)}
    (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- Parameter correspondence between a directed strip and the original band.
The physical height agrees everywhere. The full spatial equality holds outside
the part of the collar where the width coordinate was straightened. -/
def Band.TracksCompressedCore (D B : Band) (offset : ℝ) (plane : Base) (margin : ℝ)
    (τ : IntervalReparam) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, let old := B.param (1/2,τ.toFun (1/2,B.start.atDistance t))
    (D.param (1/2,t)).2.2 = offset + old.2.2 / 2 ∧
      (margin ≤ plane.atDistance old.2.2 → D.param (1/2,t) = compressHeight offset old)

private theorem tracks_forward {D B : Band} (h : B.SamePresentation D)
    {τ : IntervalReparam} {plane : Base} {margin : ℝ} (offset : ℝ)
    (track : ∀ p ∈ unitSquare, let old := B.param (p.1,τ.toFun p)
      (D.param p).2.2 = old.2.2 ∧ (margin ≤ plane.atDistance old.2.2 → D.param p = old)) :
    (D.forward.compress offset).TracksCompressedCore B offset plane margin τ := by
  intro t ht
  have half : D.start.atDistance (1/2) = 1/2 := by
    cases D.start <;> norm_num [Base.atDistance,Base.coordinate,Base.inwardSign]
  have eq : (D.forward.compress offset).param (1/2,t) =
      compressHeight offset (D.param (1/2,B.start.atDistance t)) := by
    change compressHeight offset (D.forward.param (1/2,t)) = _
    rw [D.forward_param,half,h.start]
  obtain ⟨hz,hp⟩ := track (1/2,B.start.atDistance t) ⟨by norm_num,B.start.mapsTo_atDistance ht⟩
  dsimp only
  rw [eq]
  exact ⟨congrArg (fun z : ℝ ↦ offset + z/2) hz, fun hm ↦ congrArg _ (hp hm)⟩

/-- Both families of original bands admit simultaneously matched directed strip
charts with controlled cores, for any prescribed positive collar margins. -/
theorem exists_sliced_chainPieces {loMargin hiMargin : ℝ} (hl : 0 < loMargin) (hh : 0 < hiMargin) :
    ∃ P : ChainPieces G H,
      (∀ b, ∃ τ, (P.band (.inl b)).TracksCompressedCore (G.surface.band b) 0 .top loMargin τ) ∧
      ∀ b, ∃ τ, (P.band (.inr b)).TracksCompressedCore (H.surface.band b) (1/2) .bottom hiMargin τ := by
  classical
  obtain ⟨m,_,lo⟩ := G.surface.exists_sliced_normalized_bands .top hl
  obtain ⟨n,_,hi⟩ := H.surface.exists_sliced_normalized_bands .bottom hh
  let v := max m n
  choose D τ low lowTrack lower using lo v (le_max_left ..)
  choose E σ high highTrack upper using hi v (le_max_right ..)
  let F : StackBand G.surface H.surface → Band :=
    Sum.elim (fun b ↦ (D b).forward.compress 0) (fun b ↦ (E b).forward.compress (1/2))
  have lowerData (b) := compress_forward_data (D b) _ (low b) 0
  have upperData (b) := compress_forward_data (E b) _ (high b) (1/2)
  refine ⟨⟨F,fun b ↦ by cases b <;> rfl,?_,?_,?_,?_,?_⟩,
    fun b ↦ ⟨τ b,tracks_forward (low b) 0 (lowTrack b)⟩,
    fun b ↦ ⟨σ b,tracks_forward (high b) (1/2) (highTrack b)⟩⟩
  · rintro (b|b)
    · exact (lowerData b).1
    · exact (upperData b).1
  · rintro (b|b)
    · exact (lowerData b).2.1
    · exact (upperData b).2.1
  · rintro (b|b)
    · exact (lowerData b).2.2.1
    · exact (upperData b).2.2.1
  · rintro (b|b)
    · exact (lowerData b).2.2.2
    · exact (upperData b).2.2.2
  · intro b c step x
    obtain ⟨i,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := step
    all_goals
      let l := G.surface.freeEnd .top i
      let u := H.surface.freeEnd .bottom i
      obtain ⟨a,ha,lowGerm⟩ := lower l.1 i rfl
      obtain ⟨d,hd,highGerm⟩ := upper u.1 i rfl
      have hl := seam_germ i .top l.2 ha lowGerm x
      have hu := seam_germ i .bottom u.2 hd highGerm x
    · change (b,(StackBand.start G H b).opposite) = (.inl l.1,l.2) at h₁
      change (c,StackBand.start G H c) = (.inr u.1,u.2) at h₂
      obtain ⟨rfl,he⟩ := Prod.mk.inj h₁
      obtain ⟨rfl,he'⟩ := Prod.mk.inj h₂
      change (G.surface.band l.1).start.opposite = l.2 at he
      have hl' : (D l.1).start ≠ l.2 := by rw [(low _).start,← he]; cases (G.surface.band l.1).start <;> decide
      have hu' : (E u.1).start = u.2 := (high _).start.trans he'
      simp only [hl',hu',ite_false,ite_true,halfOffset,Base.opposite,add_zero,Prod.mk.eta] at hl hu
      exact hl.trans hu.symm
    · change (b,(StackBand.start G H b).opposite) = (.inr u.1,u.2) at h₁
      change (c,StackBand.start G H c) = (.inl l.1,l.2) at h₂
      obtain ⟨rfl,he⟩ := Prod.mk.inj h₁
      obtain ⟨rfl,he'⟩ := Prod.mk.inj h₂
      change (H.surface.band u.1).start.opposite = u.2 at he
      have hu' : (E u.1).start ≠ u.2 := by rw [(high _).start,← he]; cases (H.surface.band u.1).start <;> decide
      have hl' : (D l.1).start = l.2 := (low _).start.trans he'
      simp only [hl',hu',ite_false,ite_true,halfOffset,Base.opposite,add_zero,Prod.mk.eta] at hl hu
      exact hu.trans hl.symm

end Turaev94.RibbonGraphs
