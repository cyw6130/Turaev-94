/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainStraightening
public import Turaev94.RibbonGraphs.CategoryProofs.ChainInterval
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Horizontal slices of a straightened free end

A short constant-height slice crosses the whole standard interval. To see
surjectivity, compactness separates the same slot from the part of the chart
outside the straightened collar. This also handles a band with both bases
in the same boundary plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

theorem Base.atDistance_involutive (e : Base) : Involutive e.atDistance := by
  intro t
  cases e <;> simp [Base.atDistance,Base.coordinate,Base.inwardSign]

theorem Base.atDistance_zero (e : Base) : e.atDistance 0 = e.coordinate := by
  simp [Base.atDistance]

theorem Base.mapsTo_atDistance (e : Base) : MapsTo e.atDistance (Icc (0:ℝ) 1) (Icc 0 1) := by
  intro t ht
  cases e <;> simp only [Base.atDistance,Base.coordinate,Base.inwardSign,mem_Icc] <;>
    constructor <;> linarith [ht.1,ht.2]

theorem Base.abs_atDistance_sub (e : Base) (t : ℝ) :
    |e.atDistance t-e.coordinate| = |t| := by
  cases e <;> simp [Base.atDistance,Base.coordinate,Base.inwardSign]

namespace RibbonSurface

variable (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l))

/-- The chart of a free end in width and reparametrized inward distance. -/
noncomputable def inwardChart (g : IntervalReparam) (p : ℝ × ℝ) : Space :=
  let b := G.freeEnd e i
  (G.band b.1).param (p.1,b.2.atDistance (g.toFun p))

theorem contDiff_inwardChart (g : IntervalReparam) : ContDiff ℝ ∞ (G.inwardChart e i g) := by
  unfold inwardChart Base.atDistance
  exact (G.band _).smooth.comp (contDiff_fst.prodMk
    (contDiff_const.add (g.smooth.mul contDiff_const)))

theorem inwardChart_embedding (g : IntervalReparam) : InjOn (G.inwardChart e i g) unitSquare := by
  rintro ⟨x,t⟩ hp ⟨y,z⟩ hq he
  let b := G.freeEnd e i
  have mem (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
      (p.1,b.2.atDistance (g.toFun p)) ∈ unitSquare :=
    ⟨hp.1,b.2.mapsTo_atDistance ((g.bijective p.1 hp.1).mapsTo hp.2)⟩
  obtain ⟨rfl,h⟩ := Prod.mk.inj ((G.band b.1).embedding (mem _ hp) (mem _ hq) he)
  exact Prod.ext rfl ((g.bijective x hp.1).injOn hp.2 hq.2 (b.2.atDistance_involutive.injective h))

theorem inwardChart_support (g : IntervalReparam) :
    G.inwardChart e i g '' unitSquare = (G.band (G.freeEnd e i).1).support := by
  let b := G.freeEnd e i
  ext p
  constructor
  · rintro ⟨⟨x,t⟩,hp,rfl⟩
    exact ⟨(x,b.2.atDistance (g.toFun (x,t))),⟨hp.1,b.2.mapsTo_atDistance ((g.bijective x hp.1).mapsTo hp.2)⟩,rfl⟩
  · rintro ⟨⟨x,t⟩,hp,rfl⟩
    obtain ⟨s,hs,h⟩ := (g.bijective x hp.1).surjOn (b.2.mapsTo_atDistance hp.2)
    exact ⟨(x,s),⟨hp.1,hs⟩,congrArg (fun z ↦ (G.band b.1).param (x,z))
      ((congrArg b.2.atDistance h).trans (b.2.atDistance_involutive t))⟩

private theorem inwardChart_base (g : IntervalReparam) :
    (fun x ↦ G.inwardChart e i g (x,0)) '' Icc 0 1 = standardInterval i e.coordinate := by
  rw [← G.base_freeEnd]
  exact image_congr fun x hx ↦ by simp [inwardChart,g.at_zero x hx,Base.atDistance_zero]

private theorem slot_eq_of_near {n : ℕ} {i j : Fin n} {p : Space}
    (hp : p ∈ standardInterval j p.2.2) (hw : |p.1-(i.val+1)| < 1/3) : j = i := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hw
  obtain ⟨hl,hr⟩ := hp.1
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have hj : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith
  · have hj : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith

/-- When inward height is linear on a parameter collar, its sufficiently short
constant-parameter slices are exactly the physical width intervals of the slot. -/
theorem exists_inwardChart_full_slices (g : IntervalReparam) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d)
    (height : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) d,
      G.inwardHeight e i (x,g.toFun (x,t)) = c*t) :
    ∃ w > 0, w ≤ d ∧ ∀ t ∈ Icc (0:ℝ) w,
      (fun x ↦ G.inwardChart e i g (x,t)) '' Icc 0 1 = standardInterval i (e.atDistance (c*t)) := by
  let P := G.inwardChart e i g
  have hs := G.contDiff_inwardChart e i g
  have base := G.inwardChart_base e i g
  have zcoord (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) d) :
      (P (x,t)).2.2 = e.atDistance (c*t) :=
    (e.atDistance_involutive _).symm.trans (congrArg e.atDistance (height x hx t ht))
  obtain ⟨a,ha,sep⟩ := exists_pos_strip_subset
    (isOpen_lt ((hs.continuous.fst.sub continuous_const).abs) continuous_const
      (g := fun _ ↦ (1/3 : ℝ)) (f := fun q ↦ |(P q).1-(i.val+1)|)) (by
      intro x hx
      have hp := base ▸ mem_image_of_mem (fun x ↦ P (x,0)) hx
      change |(P (x,0)).1-(i.val+1)| < 1/3
      apply abs_lt.mpr
      exact ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
  let K := {p : ℝ × ℝ | p ∈ unitSquare ∧ d ≤ p.2 ∧
    (P p).1 ∈ Icc ((i.val:ℝ)+1-1/10) (i.val+1+1/10) ∧ (P p).2.1 = 0}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_Icc.preimage hs.continuous.fst).inter (isClosed_eq hs.continuous.snd.fst continuous_const)))
  have gap (p : ℝ × ℝ) (hp : p ∈ K) : 0 < |(P p).2.2-e.coordinate| := by
    apply abs_pos.mpr
    intro he
    have hslot : P p ∈ standardInterval i e.coordinate := ⟨hp.2.2.1,hp.2.2.2,sub_eq_zero.mp he⟩
    obtain ⟨u,hu,heq⟩ := base.symm ▸ hslot
    have eq := G.inwardChart_embedding e i g
      (show (u,0) ∈ unitSquare from ⟨hu,le_rfl,zero_le_one⟩) hp.1 heq
    have hh := congrArg Prod.snd eq
    change 0 = p.2 at hh
    linarith [hp.2.1]
  obtain ⟨b,hb,hgap⟩ := hK.exists_forall_le' (hs.continuous.snd.snd.sub continuous_const).abs.continuousOn gap
  obtain ⟨f,hf,free⟩ := G.exists_freeEnd_collar e i
  obtain ⟨v,hv,collar⟩ := G.exists_collar_at_plane e
  let E := min 1 (min v (min f (b/2)))
  have hE : 0 < E := lt_min zero_lt_one (lt_min hv (lt_min hf (half_pos hb)))
  let w := min (min d a) (min 1 (E/c))
  have hw : 0 < w := lt_min (lt_min hd ha) (lt_min zero_lt_one (div_pos hE hc))
  have wd : w ≤ d := (min_le_left ..).trans (min_le_left ..)
  have wa : w ≤ a := (min_le_left ..).trans (min_le_right ..)
  have w₁ : w ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  refine ⟨w,hw,wd,fun t ht ↦ ?_⟩
  have hE' : c*t ≤ E := by
    rw [mul_comm,← le_div_iff₀ hc]
    exact ht.2.trans ((min_le_right ..).trans (min_le_right ..))
  have z₀ := mul_nonneg hc.le ht.1
  have z₁ : c*t ≤ 1 := hE'.trans (min_le_left ..)
  have dist := e.abs_atDistance_sub (c*t)
  rw [abs_of_nonneg z₀] at dist
  have slab := e.mapsTo_atDistance ⟨z₀,z₁⟩
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hz := zcoord x hx t ⟨ht.1,ht.2.trans wd⟩
    have hsupp : P (x,t) ∈ G.support := G.band_subset _ ((G.inwardChart_support e i g) ▸
      mem_image_of_mem P (show (x,t) ∈ unitSquare from ⟨hx,ht.1,ht.2.trans w₁⟩))
    have close : |(P (x,t)).2.2-e.coordinate| ≤ v := by
      rw [hz,dist]; exact hE'.trans ((min_le_right ..).trans (min_le_left ..))
    obtain ⟨j,hj⟩ := (collar _ (hz ▸ slab) close).mp hsupp
    obtain rfl := slot_eq_of_near hj (sep x hx t ⟨ht.1,ht.2.trans wa⟩)
    exact ⟨hj.1,hj.2.1,hz⟩
  · intro hp
    have hz := hp.2.2
    have near : |p.2.2-e.coordinate| ≤ f := by
      rw [hz,dist]; exact hE'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    have hband := (free p (hz ▸ slab) near (hz ▸ hp)).1
    obtain ⟨q,hq,he⟩ := (G.inwardChart_support e i g).symm ▸ hband
    change P q = p at he
    have hqd : q.2 < d := by
      by_contra! hn
      have hqK : q ∈ K := ⟨hq,hn,he.symm ▸ hp.1,he.symm ▸ hp.2.1⟩
      have bound := hgap q hqK
      change b ≤ |(P q).2.2-e.coordinate| at bound
      rw [he,hz,dist] at bound
      have hh : E ≤ b/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
      linarith
    have eq := zcoord q.1 hq.1 q.2 ⟨hq.2.1,hqd.le⟩
    have time := e.atDistance_involutive.injective
      (eq.symm.trans ((congrArg (fun p : Space ↦ p.2.2) he).trans hz))
    exact ⟨q.1,hq.1,(congrArg (fun u ↦ P (q.1,u)) ((mul_right_inj' hc.ne').mp time).symm).trans he⟩

end RibbonSurface

end Turaev94.RibbonGraphs
