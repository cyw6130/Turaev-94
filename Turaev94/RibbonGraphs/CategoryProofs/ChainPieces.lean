/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainCompression
public import Turaev94.RibbonGraphs.CategoryProofs.ChainDirection
public import Turaev94.RibbonGraphs.CategoryProofs.ChainTable

/-!
# Compatible directed pieces in both halves of a stack

Compress the normalized charts and turn each one to follow its core. At an
upward cut the width runs left to right in both charts. At a downward cut it
runs right to left in both. The physical affine formulas coincide on a whole
neighborhood of the cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory MonoidalCategory
open scoped Topology ContDiff

/-- Offset of the half-slab incident to the indicated joining plane. -/
private noncomputable def halfOffset : Base → ℝ
  | .top => 0
  | .bottom => 1/2

private noncomputable def seamParam {n : ℕ} (i : Fin n) (outgoing : Base) (c : ℝ) (p : ℝ × ℝ) : Space :=
  ((i.val:ℝ)+1-1/10+outgoing.opposite.atDistance p.1/5,0,1/2+outgoing.opposite.inwardSign*c*p.2/2)

private theorem seam_germ {D : Band} {n : ℕ} (i : Fin n) (plane a : Base) {c d : ℝ}
    (hd : 0 < d) (h : ∀ p : ℝ × ℝ, a.atDistance p.2 < d →
      D.param p = freeCollarParam i plane a c (p.1,a.atDistance p.2)) (x : ℝ) :
    let t : ℝ := if D.start = a then 0 else 1
    let side := if D.start = a then plane.opposite else plane
    (fun p : ℝ × ℝ ↦ (D.forward.compress (halfOffset plane)).param (p.1,p.2+t)) =ᶠ[𝓝 (x,0)]
      seamParam i side c := by
  let t : ℝ := if D.start = a then 0 else 1
  have z : a.atDistance (D.start.atDistance (0+t)) = 0 := by
    cases a <;> cases H : D.start <;> norm_num [t,H,Base.atDistance,Base.coordinate,Base.inwardSign]
  have continuous : Continuous (fun p : ℝ × ℝ ↦ a.atDistance (D.start.atDistance (p.2+t))) := by
    dsimp [Base.atDistance]; fun_prop
  have near := (continuous.continuousAt (x := (x,0))).eventually_lt continuousAt_const
    (show a.atDistance (D.start.atDistance (0+t)) < d by rw [z]; exact hd)
  filter_upwards [near] with p hp
  change compressHeight _ (D.param (D.start.atDistance p.1,D.start.atDistance (p.2+t))) = _
  rw [h _ hp]
  cases a <;> cases plane <;> cases H : D.start <;>
    simp [seamParam,freeCollarParam,t,H,Base.opposite,Base.atDistance,Base.coordinate,
      Base.inwardSign,halfOffset,compressHeight] <;> ring

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- The physical image of the starting or terminal base of an original piece, when
read in core direction in its half-slab. -/
noncomputable def StackBand.directedBase (b : StackBand G.surface H.surface) (a : Base) : Set Space :=
  let d := stackBandData G H b
  compressHeight d.1 '' d.2.1.base (if a = .bottom then d.2.1.start else d.2.1.start.opposite)

/-- Directed strip charts normalized simultaneously on both sides of the joining plane. -/
structure ChainPieces where
  band : StackBand G.surface H.surface → Band
  start : ∀ b, (band b).start = .bottom
  support : ∀ b, (band b).support = compressedBand G.surface H.surface b
  orientation : ∀ b, let d := stackBandData G H b
    (band b).orientedSupport = compressTangent d.1 '' d.2.1.orientedSupport
  direction : ∀ b, let d := stackBandData G H b
    (band b).directedSide = compressHeight d.1 '' d.2.1.directedSide
  bases : ∀ b e, (band b).base e = b.directedBase G H e
  matched : ∀ b c, StackBand.Step G H b c → StripChain.Matched (band b).toSmoothPatch (band c).toSmoothPatch

private theorem compress_forward_data (D B : Band) (h : B.SamePresentation D) (a : ℝ) :
    let P := D.forward.compress a
    P.support = compressHeight a '' B.support ∧
    P.orientedSupport = compressTangent a '' B.orientedSupport ∧
    P.directedSide = compressHeight a '' B.directedSide ∧
    ∀ e, P.base e = compressHeight a '' B.base (if e = .bottom then B.start else B.start.opposite) := by
  dsimp only
  refine ⟨(D.forward.toSmoothPatch.compress_support a).trans ?_,
    (D.forward.toSmoothPatch.compress_orientedSupport a).trans ?_,
    (D.forward.compress_directedSide a).trans ?_,fun e ↦ (D.forward.toSmoothPatch.compress_base a e).trans ?_⟩
  · rw [D.forward_support,h.support]
  · rw [D.forward_orientedSupport,h.orientation]
  · rw [D.forward_directedSide,h.direction]
  · rw [D.forward_base,h.start,h.bases]

theorem nonempty_chainPieces : Nonempty (ChainPieces G H) := by
  classical
  obtain ⟨m,_,lo⟩ := G.surface.exists_normalized_bands .top
  obtain ⟨n,_,hi⟩ := H.surface.exists_normalized_bands .bottom
  let v := max m n
  choose D low lower using lo v (le_max_left ..)
  choose E high upper using hi v (le_max_right ..)
  let F : StackBand G.surface H.surface → Band :=
    Sum.elim (fun b ↦ (D b).forward.compress 0) (fun b ↦ (E b).forward.compress (1/2))
  have lowerData (b) := compress_forward_data (D b) _ (low b) 0
  have upperData (b) := compress_forward_data (E b) _ (high b) (1/2)
  refine ⟨⟨F,fun b ↦ by cases b <;> rfl,?_,?_,?_,?_,?_⟩⟩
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
