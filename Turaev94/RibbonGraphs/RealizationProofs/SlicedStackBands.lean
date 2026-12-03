/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainNormalization
import all Turaev94.RibbonGraphs.CategoryProofs.ChainNormalization
import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackCollar

/-!
# Normalized joining bands with controlled cores

Normalize both ends simultaneously. A single increasing longitudinal coordinate
tracks the old core height across the entire band, including a band whose two
ends both lie in the joining plane. Away from that plane it tracks the spatial
point as well.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

private def IntervalReparam.identity : IntervalReparam where
  toFun := Prod.snd
  smooth := contDiff_snd
  bijective _ _ := bijOn_id _
  positive _ _ _ _ := by simp

private noncomputable def IntervalReparam.thenAlong (g h : IntervalReparam) : IntervalReparam where
  toFun p := h.toFun (p.1,g.toFun p)
  smooth := h.smooth.comp (contDiff_fst.prodMk g.smooth)
  bijective x hx := (h.bijective x hx).comp (g.bijective x hx)
  positive x hx t ht := by
    have dg : DifferentiableAt ℝ (fun z ↦ g.toFun (x,z)) t := (g.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) t
    have dh : DifferentiableAt ℝ (fun z ↦ h.toFun (x,z)) (g.toFun (x,t)) := (h.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
      (g.toFun (x,t))
    exact ((dh.hasDerivAt.comp t dg.hasDerivAt).deriv.symm ▸
      mul_pos (h.positive x hx _ ((g.bijective x hx).mapsTo ht)) (g.positive x hx t ht))

private def BandReparam.Tracks (φ : BandReparam) (τ : IntervalReparam) (B : Band)
    (e : Base) (margin : ℝ) : Prop :=
  ∀ p ∈ unitSquare, let old := B.param (p.1,τ.toFun p)
    (B.param (φ.toFun p)).2.2 = old.2.2 ∧
      (margin ≤ e.atDistance old.2.2 → B.param (φ.toFun p) = old)

private theorem exists_end_maps (G : RibbonSurface k l) (plane : Base)
    (b : Fin G.bands) (a : Base) (c margin : ℝ)
    (atSlot : ∀ i : Fin (plane.slots k l), ∃ (g h : IntervalReparam) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) δ,
        G.inwardChart plane i g (h.toFun (t,x),t) =
          freeCollarParam i plane (G.freeEnd plane i).2 c (x,t)) ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (1/2:ℝ) 1, g.toFun (x,t) = t ∧ h.toFun (t,x) = x) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        (G.inwardChart plane i g (h.toFun (t,x),t)).2.2 = (G.inwardChart plane i g (x,t)).2.2 ∧
        (margin ≤ plane.atDistance (G.inwardChart plane i g (x,t)).2.2 → h.toFun (t,x) = x)) :
    ∃ (φ : BandReparam) (τ : IntervalReparam),
      (∀ p ∈ unitSquare, 1/2 ≤ a.atDistance p.2 → φ.toFun p = p ∧ τ.toFun p = p.2) ∧
      φ.Tracks τ (G.band b) plane margin ∧
      ∀ i, G.freeEnd plane i = (b,a) → ∃ d > 0, ∀ p ∈ unitSquare, a.atDistance p.2 ≤ d →
        (G.band b).param (φ.toFun p) = freeCollarParam i plane a c (p.1,a.atDistance p.2) := by
  by_cases ex : ∃ i, G.freeEnd plane i = (b,a)
  · obtain ⟨i,he⟩ := ex
    obtain ⟨g,h,d,hd,chart,far,track⟩ := atSlot i
    refine ⟨collarReparam a g h,g.fromBase a,?_,?_,?_⟩
    · intro p hp ht
      obtain ⟨h₁,h₂⟩ := far p.1 hp.1 _ ⟨ht,(a.mapsTo_atDistance hp.2).2⟩
      rw [show p = (p.1,p.2) from rfl,collarReparam_apply,h₂,h₁,a.atDistance_involutive]
      refine ⟨rfl,?_⟩
      change a.atDistance (g.toFun (p.1,a.atDistance p.2)) = p.2
      rw [h₁,a.atDistance_involutive]
    · intro p hp
      obtain ⟨hz,hw⟩ := track p.1 hp.1 _ (a.mapsTo_atDistance hp.2)
      simp only [RibbonSurface.inwardChart,he] at hz hw
      exact ⟨hz,fun hfar ↦ by
        change (G.band b).param ((collarReparam a g h).toFun (p.1,p.2)) = _
        rw [collarReparam_apply,hw hfar]
        rfl⟩
    · intro j hj
      obtain rfl := G.freeEnd_injective plane (hj.trans he.symm)
      refine ⟨d,hd,fun p hp ht ↦ ?_⟩
      rw [show p = (p.1,p.2) from rfl,collarReparam_apply]
      simpa only [RibbonSurface.inwardChart,he] using
        chart p.1 hp.1 _ ⟨(a.mapsTo_atDistance hp.2).1,ht⟩
  · exact ⟨BandReparam.refl,IntervalReparam.identity,fun _ _ _ ↦ ⟨rfl,rfl⟩,
      fun _ _ ↦ ⟨rfl,fun _ ↦ rfl⟩,fun i hi ↦ (ex ⟨i,hi⟩).elim⟩

/-- Choose a common seam speed for the plane and a normalized chart for each
band. The comparison parameter has positive speed, and gives the original
height on the whole square and the original chart off the specified collar. -/
theorem RibbonSurface.exists_sliced_normalized_bands (G : RibbonSurface k l) (plane : Base)
    {margin : ℝ} (hm : 0 < margin) :
    ∃ M > 0, ∀ c ≥ M, ∀ b : Fin G.bands, ∃ (D : Band) (τ : IntervalReparam),
      (G.band b).SamePresentation D ∧
      (∀ p ∈ unitSquare, let old := (G.band b).param (p.1,τ.toFun p)
        (D.param p).2.2 = old.2.2 ∧ (margin ≤ plane.atDistance old.2.2 → D.param p = old)) ∧
      ∀ i : Fin (plane.slots k l), (G.freeEnd plane i).1 = b →
        let a := (G.freeEnd plane i).2
        ∃ d > 0, ∀ p : ℝ × ℝ, a.atDistance p.2 < d →
          D.param p = freeCollarParam i plane a c (p.1,a.atDistance p.2) := by
  classical
  choose m _ hm' using fun i ↦ G.exists_freeEnd_sliced_collar plane i hm
  obtain ⟨u,hu⟩ := (finite_range m).bddAbove
  let M := max u 1
  refine ⟨M,zero_lt_one.trans_le (le_max_right ..),fun c hc b ↦ ?_⟩
  choose φ τ fix track charts using fun a ↦ exists_end_maps G plane b a c margin
    (fun i ↦ hm' i c ((hu (mem_range_self i)).trans ((le_max_left ..).trans hc)))
  let ψ := (φ .bottom).trans (φ .top)
  let σ := (τ .bottom).thenAlong (τ .top)
  let B := (G.band b).reparam ψ
  have model (a : Base) : ∃ f : ℝ × ℝ → Space, ContDiff ℝ ∞ f ∧
      (∃ d > 0, ∀ p ∈ unitSquare, a.atDistance p.2 ≤ d → B.param p = f p) ∧
      ∀ i, G.freeEnd plane i = (b,a) → ∀ p : ℝ × ℝ,
        f p = freeCollarParam i plane a c (p.1,a.atDistance p.2) := by
    by_cases ex : ∃ i, G.freeEnd plane i = (b,a)
    · obtain ⟨i,he⟩ := ex
      obtain ⟨d,hd,eq⟩ := charts a i he
      refine ⟨fun p ↦ freeCollarParam i plane a c (p.1,a.atDistance p.2),?_,
        ⟨min d (1/2),lt_min hd (by norm_num),fun p hp ht ↦ ?_⟩,?_⟩
      · unfold freeCollarParam Base.atDistance
        fun_prop
      · change (G.band b).param (ψ.toFun p) = _
        rw [reparam_on_half φ (fun a p h l ↦ (fix a p h l).1) a p hp (ht.trans (min_le_right ..))]
        exact eq p hp (ht.trans (min_le_left ..))
      · intro j hj p
        rw [G.freeEnd_injective plane (hj.trans he.symm)]
    · exact ⟨B.param,B.smooth,⟨1,zero_lt_one,fun _ _ _ ↦ rfl⟩,fun i hi ↦ (ex ⟨i,hi⟩).elim⟩
  choose F sm inside onSlot using model
  obtain ⟨D,hD,eqD,germs⟩ := exists_two_collar_extensions B F sm inside
  refine ⟨D,σ,samePresentation _ D ψ hD eqD,?_,fun i hi ↦ ?_⟩
  · intro p hp
    obtain ⟨a,ha⟩ : ∃ a : Base, a.atDistance p.2 ≤ 1/2 := by
      rcases le_total p.2 (1/2) with h|h
      · exact ⟨.bottom,by simpa [Base.atDistance,Base.coordinate,Base.inwardSign] using h⟩
      · exact ⟨.top,by simp only [Base.atDistance,Base.coordinate,Base.inwardSign]; linarith⟩
    have hφ := reparam_on_half φ (fun a p h l ↦ (fix a p h l).1) a p hp ha
    have hτ := reparam_on_half (fun a ↦ (τ a).longitudinalEdges)
      (fun a p h l ↦ Prod.ext rfl (fix a p h l).2) a p hp ha
    have hσ : σ.toFun p = (τ a).toFun p := congrArg Prod.snd hτ
    dsimp only
    rw [eqD hp,hσ]
    change ( (G.band b).param (ψ.toFun p)).2.2 = _ ∧ (_ → (G.band b).param (ψ.toFun p) = _)
    rw [hφ]
    exact track a p hp
  · obtain ⟨d,hd,eq⟩ := germs (G.freeEnd plane i).2
    exact ⟨d,hd,fun p hp ↦ (eq p hp).trans (onSlot _ i (Prod.ext hi rfl) p)⟩

end Turaev94.RibbonGraphs
