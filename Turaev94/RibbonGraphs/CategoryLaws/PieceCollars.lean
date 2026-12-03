/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.CollarOrientation
public import Turaev94.RibbonGraphs.Vertical
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Turaev94.RibbonGraphs.Stacking

/-!
# Uniform collars for decorated pieces

One width works for every free interval at the chosen plane. Within this
collar the positive transverse half-space is independent of height, and the
annuli and coupons are absent.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set

/-- The standard transverse half-space of a vertical rectangle. -/
theorem mem_verticalBand_orientedSupport {n : ℕ} (i : Fin n) (dir : Base) (p w : Space) :
    (p,w) ∈ (verticalBand i dir).orientedSupport ↔
      p.2.2 ∈ Icc 0 1 ∧ p ∈ standardInterval i p.2.2 ∧ w.2.1 < 0 := by
  have sign (q : ℝ × ℝ) :
      0 < orientedVolume (fderiv ℝ (rectangleParam i) q (1,0))
        (fderiv ℝ (rectangleParam i) q (0,1)) w ↔ w.2.1 < 0 := by
    rw [rectangleParam_fderiv]
    change 0 < orientedVolume (1/5*1, 0, 0) (1/5*0, 0, 1) w ↔ _
    simp only [orientedVolume]
    constructor <;> intro h <;> linarith
  change (∃ q ∈ unitSquare, rectangleParam i q = p ∧
    0 < orientedVolume (fderiv ℝ (rectangleParam i) q _) (fderiv ℝ (rectangleParam i) q _) w) ↔ _
  simp_rw [sign]
  have split : (∃ q ∈ unitSquare, rectangleParam i q = p ∧ w.2.1 < 0) ↔
      p ∈ (verticalBand i dir).support ∧ w.2.1 < 0 := by
    constructor
    · rintro ⟨q,hq,he,hw⟩
      exact ⟨⟨q,hq,he⟩,hw⟩
    · rintro ⟨⟨q,hq,he⟩,hw⟩
      exact ⟨q,hq,he,hw⟩
  rw [split]
  change p ∈ (verticalBand i dir).support ∧ w.2.1 < 0 ↔ _
  rw [mem_verticalBand_iff]
  tauto

namespace RibbonSurface

/-- The oriented free slots contributed by one band to a vertical collar. -/
def bandSlot (G : RibbonSurface k l) (e : Base) (b : Fin G.bands) (x y v : ℝ) : Prop :=
  (∃ i : Fin (e.slots k l), (G.freeEnd e i).1 = b ∧ (x,y,0) ∈ standardInterval i 0) ∧ v < 0

/-- Piecewise collar data, including the case of a plane with no free ends. -/
theorem exists_piece_collar (G : RibbonSurface k l) (e : Base) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ p : Space, p ∈ slab → |p.2.2 - e.coordinate| < d →
      (∀ b w, (p,w) ∈ (G.band b).orientedSupport ↔ G.bandSlot e b p.1 p.2.1 w.2.1) ∧
      (∀ a, p ∉ (G.annulus a).support) ∧ ∀ q, p ∉ (G.coupon q).support := by
  choose widths pos hwidth using G.exists_freeEnd_collar e
  obtain ⟨c,hc,hmin⟩ := isCompact_univ.exists_forall_le'
    (continuous_of_discreteTopology (f := widths)).continuousOn (fun i _ ↦ pos i)
  obtain ⟨a,ha,orient⟩ := G.exists_band_orientation_collar e
  obtain ⟨z,hz,collar⟩ := G.exists_collar_at_plane e
  let d := min 1 (min c (min a z))
  have dc : d ≤ c := (min_le_right ..).trans (min_le_left ..)
  have da : d ≤ a := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have dz : d ≤ z := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨d, lt_min zero_lt_one (lt_min hc (lt_min ha hz)), min_le_left .., ?_⟩
  intro p hs hd
  have slots := collar p hs (hd.le.trans dz)
  have piece (i : Fin (e.slots k l)) := hwidth i p hs (hd.le.trans (dc.trans (hmin i trivial)))
  refine ⟨fun b w ↦ ?_, fun a h ↦ ?_, fun q h ↦ ?_⟩
  · rw [orient b p w (hd.trans_le da), bandSlot]
    apply and_congr_left'
    constructor
    · intro hb
      obtain ⟨i,hi⟩ := slots.mp (G.band_subset b hb)
      exact ⟨i, ((piece i hi).2.1 b hb).symm,
        (mem_standardInterval_change_height i p.1 p.2.1 p.2.2 0).mp hi⟩
    · rintro ⟨i,rfl,hi⟩
      exact (piece i ((mem_standardInterval_change_height i p.1 p.2.1 0 p.2.2).mp hi)).1
  · obtain ⟨i,hi⟩ := slots.mp (G.annulus_subset a h)
    exact (piece i hi).2.2.1 a h
  · obtain ⟨i,hi⟩ := slots.mp (G.coupon_subset q h)
    exact (piece i hi).2.2.2 q h

end RibbonSurface

end Turaev94.RibbonGraphs

