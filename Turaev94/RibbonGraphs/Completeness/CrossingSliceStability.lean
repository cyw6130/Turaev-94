/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CutNeighborhoods
public import Turaev94.RibbonGraphs.Completeness.CrossingNeighborhoods

/-!
# Local constancy of the whole slice at a transverse crossing

Continue both branch parameters by the implicit function theorem. At their common
height all other branches meet the horizontal cut regularly. The double point
condition identifies the only branches on the separating abscissa. The rank and
signed crossing generator therefore persist, determining both ordinary contexts
from the incoming cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Filter Set CategoryTheory StandardProjection
open scoped ContDiff Topology

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (I : AmbientIsotopy) (G : ColoredRibbonSurface C s t)

private theorem core_picture (t ht coll) (r : G.surface.Strand) (z : ℝ) :
    (I.timeSurface G t ht coll).surface.projectedCore r z = picture (I.movingCore G.surface r (t,z)) := by
  cases r <;> exact congrArg picture (I.atTime_endpoint t ht _)

private theorem cut_at_crossing {H : ColoredRibbonSurface C s t} {D : StandardProjection H}
    (S : HorizontalSlice D) {p q : H.surface.CorePoint} {ho hp hq}
    (cross : S.feature = .crossing p q ho hp hq) (z x : ℝ)
    (hz : (H.surface.location p).2 = z) (hx : (H.surface.location p).1 = x) :
    ∃ L : CutContext H z (Iio x), L.points.length = S.rank := by
  obtain ⟨f,L,R⟩ := S
  cases cross
  subst z x
  have h : ((Event.crossing p q).lower D + (Event.crossing p q).upper D) / 2 = (H.surface.location p).2 := by
    dsimp [Event.lower,Event.upper]
    ring
  let castCut {z z' : ℝ} {U : Set ℝ} (h : z = z') (c : CutContext H z U) : CutContext H z' U := h ▸ c
  have points {z z' : ℝ} {U : Set ℝ} (h : z = z') (c : CutContext H z U) :
      (castCut h c).points = c.points := by cases h; rfl
  exact ⟨castCut h L, congrArg List.length (points h L)⟩

/-- A transverse crossing has a smooth continuation on which its entire typed slice
word is literally constant whenever the incoming signed boundary is held fixed.
The cut at the reference time is regular and misses the ends of the parameter
charts, including the chosen cuts of the annuli. -/
theorem exists_crossing_branch_slice_word_eq {τ : ℝ} {hτ coll}
    {D : StandardProjection (I.timeSurface G τ hτ coll)}
    (S : HorizontalSlice D) (p q : (I.timeSurface G τ hτ coll).surface.CorePoint)
    {ho hp hq} (cross : S.feature = .crossing p q ho hp hq)
    (regular : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1,
      I.movingHeight G.surface r (τ,u) = ((I.timeSurface G τ hτ coll).surface.location p).2 →
      u ∈ Ioo 0 1 ∧ strandDeriv (I.movingHeight G.surface r) (τ,u) ≠ 0) :
    ∃ w : ℝ → ℝ × ℝ, w τ = (p.2.val,q.2.val) ∧ ContDiffAt ℝ ∞ w τ ∧
      (∀ᶠ t in 𝓝 τ, I.projectedCoincidence G.surface p.1 q.1 t (w t) ∧
        (I.movingCore G.surface p.1 (t,(w t).1)).2.1 < (I.movingCore G.surface q.1 (t,(w t).2)).2.1) ∧
      ∀ᶠ t in 𝓝 τ, ∀ (ht : t ∈ Icc 0 1) (hc : (I.atTime t ht).Collared)
        (E : StandardProjection (I.timeSurface G t ht hc)) (T : HorizontalSlice E)
        (hu : (w t).1 ∈ (I.timeSurface G t ht hc).surface.coreDomain p.1)
        (hv : (w t).2 ∈ (I.timeSurface G t ht hc).surface.coreDomain q.1),
        let p' : (I.timeSurface G t ht hc).surface.CorePoint := ⟨p.1, (w t).1, hu⟩
        let q' : (I.timeSurface G t ht hc).surface.CorePoint := ⟨q.1, (w t).2, hv⟩
        ∀ ho' hp' hq', T.feature = .crossing p' q' ho' hp' hq' → T.bottom = S.bottom →
          (⟨T.bottom,T.top,T.word⟩ : WordWithBoundary C) = ⟨S.bottom,S.top,S.word⟩ := by
  let H := I.timeSurface G τ hτ coll
  have loc (a : H.surface.CorePoint) : H.surface.location a = picture (I.movingCore G.surface a.1 (τ,a.2.val)) :=
    I.core_picture G τ hτ coll ..
  have depth (a : H.surface.CorePoint) : H.surface.depthCoord a = (I.movingCore G.surface a.1 (τ,a.2.val)).2.1 := by
    obtain ⟨b | b,u⟩ := a <;> exact congrArg (fun z : Space ↦ z.2.1) (I.atTime_endpoint τ hτ _)
  have tan (a : H.surface.CorePoint) : H.surface.tangent a =
      deriv (fun z ↦ picture (I.movingCore G.surface a.1 (τ,z))) a.2.val := I.tangent_timeSurface G a
  obtain ⟨w, init, smooth, stays, _⟩ := I.exists_crossing_branch G.surface p.1 q.1 τ (p.2.val,q.2.val)
    ((loc p).symm.trans (ho.1.trans (loc q))) (by rw [← depth, ← depth]; exact ho.2)
    (by rw [← tan, ← tan]; exact D.transverse p q ho)
  let P (t : ℝ) := I.movingCore G.surface p.1 (t,(w t).1)
  let edge (t : ℝ) := (P t).1
  let cut (t : ℝ) := (P t).2.2
  have moving : ContDiffAt ℝ ∞ P τ := (I.contDiff_movingCore G.surface p.1).contDiffAt.comp τ
    (contDiffAt_id.prodMk smooth.fst)
  have p₀ : picture (P τ) = H.surface.location p := by rw [loc]; simp only [P,init]
  have ed : (H.surface.location p).1 = edge τ := congrArg (Prod.fst : ℝ × ℝ → ℝ) p₀.symm
  have cz : (H.surface.location p).2 = cut τ := by
    have e := congrArg Prod.snd p₀.symm
    exact e
  obtain ⟨L, length⟩ := cut_at_crossing S cross _ _ cz ed
  have reg r u hu (h : I.movingHeight G.surface r (τ,u) = cut τ) := regular r u hu (h.trans cz.symm)
  have marked (r : G.surface.Strand) (u : ℝ) (hu : u ∈ Icc 0 1)
      (h : I.movingHeight G.surface r (τ,u) = cut τ) (hx : (I.movingCore G.surface r (τ,u)).1 = edge τ) :
      ∃ v : ℝ → ℝ, v τ = u ∧ ContinuousAt v τ ∧ ∀ᶠ t in 𝓝 τ,
        I.movingHeight G.surface r (t,v t) = cut t ∧ (I.movingCore G.surface r (t,v t)).1 = edge t := by
    have interior := (reg r u hu h).1
    have dom : u ∈ H.surface.coreDomain r := by
      cases r with
      | inl => exact hu
      | inr => exact ⟨hu.1, interior.2⟩
    let a : H.surface.CorePoint := ⟨r,u,dom⟩
    have matchPoint : H.surface.location a = H.surface.location p :=
      (loc a).trans (Prod.ext (hx.trans ed.symm) (h.trans cz.symm))
    rcases D.double_points p q a ho matchPoint with left | right
    · have strand := congrArg Sigma.fst left
      have param := congrArg (fun a : H.surface.CorePoint ↦ a.2.val) left
      change r = p.1 at strand
      refine ⟨fun t ↦ (w t).1, (congrArg Prod.fst init).trans param.symm, smooth.continuousAt.fst, ?_⟩
      rw [strand]
      exact Eventually.of_forall fun _ ↦ ⟨rfl,rfl⟩
    · have strand := congrArg Sigma.fst right
      have param := congrArg (fun a : H.surface.CorePoint ↦ a.2.val) right
      change r = q.1 at strand
      refine ⟨fun t ↦ (w t).2, (congrArg Prod.snd init).trans param.symm, smooth.continuousAt.snd, ?_⟩
      rw [strand]
      filter_upwards [stays] with t ht
      have z := congrArg Prod.snd ht.1.symm
      have x := congrArg Prod.fst ht.1.symm
      exact ⟨z,x⟩
  have ranks := I.eventually_leftContext_length_eq G (cut := cut) (edge := edge)
    moving.snd.snd moving.continuousAt.fst reg marked L
  have letters := I.eventually_crossing_read_eq G p q ho hp hq (D.transverse p q ho)
  have path : Tendsto (fun t ↦ (t,w t)) (𝓝 τ) (𝓝 (τ,p.2.val,q.2.val)) := init ▸ continuousAt_id.prodMk smooth.continuousAt
  refine ⟨w, init, smooth, stays, ?_⟩
  filter_upwards [ranks,path letters] with t rank read ht hc E T hu hv
  dsimp only
  intro ho' hp' hq' hf hb
  have loc' := I.core_picture G t ht hc p.1 (w t).1
  have hz := congrArg Prod.snd loc'
  have hx := congrArg Prod.fst loc'
  obtain ⟨M,mLength⟩ := cut_at_crossing T hf (cut t) (edge t) hz hx
  exact T.wordWithBoundary_eq_of_rank_eq S hb (mLength.symm.trans ((rank ht hc M).trans length))
    (by rw [hf,cross]; exact read ht hc hu hv ho' hp' hq')

end

end Turaev94.RibbonGraphs.AmbientIsotopy
