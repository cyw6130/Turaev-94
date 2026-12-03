/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainBand
import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport

/-!
# Simultaneous normalization at a joining plane

One speed suffices for every slot. The changes at the two ends of a given
band act on disjoint half-squares. The resulting band has its original bases,
oriented support and directed side, and an affine chart germ at every slot.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

/-- Two charts present a band with the same support, orientation, direction and bases. -/
structure Band.SamePresentation (B D : Band) : Prop where
  start : D.start = B.start
  support : D.support = B.support
  orientation : D.orientedSupport = B.orientedSupport
  direction : D.directedSide = B.directedSide
  bases : ∀ a, D.base a = B.base a

private theorem samePresentation (B D : Band) (φ : BandReparam) (h : D.start = B.start)
    (he : EqOn D.param (B.reparam φ).param unitSquare) : B.SamePresentation D where
  start := h
  support := by
    change D.param '' unitSquare = B.param '' unitSquare
    rw [image_congr he]
    change (B.param ∘ φ.toFun) '' unitSquare = _
    rw [image_comp,φ.bijective.image_eq]
  orientation := (SmoothPatch.orientedSupport_eq_of_eqOn he).trans
    (B.toSmoothPatch.reparam_orientedSupport φ.toSquareReparam)
  direction := (Band.directedSide_eq_of_eqOn he h).trans (B.reparam_directedSide φ)
  bases a := (SmoothPatch.base_eq_of_eqOn he a).trans (B.reparam_base φ a)

private theorem exists_two_collar_extensions (B : Band) (F : Base → ℝ × ℝ → Space)
    (s : ∀ a, ContDiff ℝ ∞ (F a)) (h : ∀ a : Base, ∃ d > 0, ∀ p ∈ unitSquare,
      a.atDistance p.2 ≤ d → B.param p = F a p) :
    ∃ D : Band, D.start = B.start ∧ EqOn D.param B.param unitSquare ∧
      ∀ a : Base, ∃ d > 0, ∀ p : ℝ × ℝ, a.atDistance p.2 < d → D.param p = F a p := by
  obtain ⟨d,hd,eq⟩ := h .bottom
  obtain ⟨E,u,hu,hE,eqE,lo,_⟩ := B.exists_collar_extension .bottom _ (s _) hd eq
  obtain ⟨d,hd,eq⟩ := h .top
  obtain ⟨D,v,hv,hD,eqD,hi,far⟩ := E.exists_collar_extension .top _ (s _) hd
    (fun p hp ht ↦ (eqE hp).trans (eq p hp ht))
  refine ⟨D,hD.trans hE,eqD.trans eqE,?_⟩
  rintro (a|a)
  · refine ⟨min u (1/2),lt_min hu (by norm_num),fun p hp ↦ (far p ?_).trans (lo p ?_)⟩
    · have ht := hp.trans_le (min_le_right ..)
      simp only [Base.atDistance,Base.coordinate,Base.inwardSign] at ht ⊢
      linarith
    · exact hp.trans_le (min_le_left ..)
  · exact ⟨v,hv,hi⟩

private theorem reparam_on_half (φ : Base → BandReparam)
    (fix : ∀ a : Base, ∀ p ∈ unitSquare, 1/2 ≤ a.atDistance p.2 → (φ a).toFun p = p)
    (a : Base) (p : ℝ × ℝ) (hp : p ∈ unitSquare) (ht : a.atDistance p.2 ≤ 1/2) :
    ((φ .bottom).trans (φ .top)).toFun p = (φ a).toFun p := by
  change (φ .top).toFun ((φ .bottom).toFun p) = _
  cases a with
  | top =>
    rw [fix .bottom p hp (by
      simp [Base.atDistance,Base.coordinate,Base.inwardSign] at ht ⊢; linarith)]
  | bottom =>
    let q := (φ .bottom).toFun p
    have hq := (φ .bottom).bijective.mapsTo hp
    apply fix .top q hq
    simp only [Base.atDistance,Base.coordinate,Base.inwardSign] at ht ⊢
    by_contra! hn
    have heq := fix .bottom q hq (by
      simp only [Base.atDistance,Base.coordinate,Base.inwardSign]; linarith)
    have eq : q = p := (φ .bottom).bijective.injOn hq hp heq
    rw [eq] at hn
    linarith

namespace RibbonSurface

variable (G : RibbonSurface k l) (plane : Base) (b : Fin G.bands)

private theorem freeEnd_injective : Injective (G.freeEnd plane) := by
  intro i j h
  have eq := G.ends.symm.injective h
  cases plane <;> cases eq <;> rfl

private theorem exists_end_reparam {c : ℝ}
    (atSlot : ∀ i : Fin (plane.slots k l), ∃ (g h : IntervalReparam) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) δ,
        G.inwardChart plane i g (h.toFun (t,x),t) =
          freeCollarParam i plane (G.freeEnd plane i).2 c (x,t)) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (1/2:ℝ) 1, g.toFun (x,t) = t ∧ h.toFun (t,x) = x)
    (a : Base) :
    ∃ φ : BandReparam, (∀ p ∈ unitSquare, 1/2 ≤ a.atDistance p.2 → φ.toFun p = p) ∧
      ∀ i, G.freeEnd plane i = (b,a) → ∃ d > 0, ∀ p ∈ unitSquare, a.atDistance p.2 ≤ d →
        (G.band b).param (φ.toFun p) = freeCollarParam i plane a c (p.1,a.atDistance p.2) := by
  by_cases ex : ∃ i, G.freeEnd plane i = (b,a)
  · obtain ⟨i,he⟩ := ex
    obtain ⟨g,h,d,hd,chart,far⟩ := atSlot i
    refine ⟨collarReparam a g h,?_,?_⟩
    · intro p hp ht
      obtain ⟨h₁,h₂⟩ := far p.1 hp.1 (a.atDistance p.2) ⟨ht,(a.mapsTo_atDistance hp.2).2⟩
      rw [collarReparam_apply,h₂,h₁,a.atDistance_involutive]
    · intro j hj
      obtain rfl := G.freeEnd_injective plane (hj.trans he.symm)
      refine ⟨d,hd,fun p hp ht ↦ ?_⟩
      have eq := chart p.1 hp.1 (a.atDistance p.2) ⟨(a.mapsTo_atDistance hp.2).1,ht⟩
      rw [show p = (p.1,p.2) from rfl,collarReparam_apply]
      simpa only [inwardChart,he] using eq
  · exact ⟨BandReparam.refl,fun _ _ _ ↦ rfl,fun i hi ↦ (ex ⟨i,hi⟩).elim⟩

/-- Choose one speed for the whole joining plane and normalize both ends of
every incident band. The affine formula holds at all real widths, as needed for
smooth concatenation of the global chart extensions. -/
theorem exists_normalized_bands :
    ∃ M > 0, ∀ c ≥ M, ∀ b : Fin G.bands, ∃ D : Band, (G.band b).SamePresentation D ∧
      ∀ i : Fin (plane.slots k l), (G.freeEnd plane i).1 = b →
        let a := (G.freeEnd plane i).2
        ∃ d > 0, ∀ p : ℝ × ℝ, a.atDistance p.2 < d →
          D.param p = freeCollarParam i plane a c (p.1,a.atDistance p.2) := by
  classical
  choose m _ hm using G.exists_freeEnd_affine_collar plane
  obtain ⟨u,hu⟩ := (finite_range m).bddAbove
  let M := max u 1
  refine ⟨M,zero_lt_one.trans_le (le_max_right ..),fun c hc b ↦ ?_⟩
  choose φ fix charts using G.exists_end_reparam plane b (c := c)
    (fun i ↦ hm i c ((hu (mem_range_self i)).trans ((le_max_left ..).trans hc)))
  let ψ := (φ .bottom).trans (φ .top)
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
        rw [reparam_on_half φ fix a p hp (ht.trans (min_le_right ..))]
        exact eq p hp (ht.trans (min_le_left ..))
      · intro j hj p
        rw [G.freeEnd_injective plane (hj.trans he.symm)]
    · exact ⟨B.param,B.smooth,⟨1,zero_lt_one,fun _ _ _ ↦ rfl⟩,fun i hi ↦ (ex ⟨i,hi⟩).elim⟩
  choose F sm inside onSlot using model
  obtain ⟨D,hD,eqD,germs⟩ := exists_two_collar_extensions B F sm inside
  refine ⟨D,samePresentation _ D ψ hD eqD,fun i hi ↦ ?_⟩
  let a := (G.freeEnd plane i).2
  obtain ⟨d,hd,eq⟩ := germs a
  exact ⟨d,hd,fun p hp ↦ (eq p hp).trans (onSlot a i (Prod.ext hi rfl) p)⟩

end RibbonSurface

end Turaev94.RibbonGraphs
