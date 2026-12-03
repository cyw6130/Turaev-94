/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedTensor

/-!
# Localizing a height isotopy to the right of a separating sheet

Use horizontal distance from the separating sheet as an invariant coordinate.
It determines the time of the height isotopy at each point. Pulling the
placement back by the terminal height gives a placement of the original inputs.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift.Deformation

open Set CategoryTheory
open scoped ContDiff

noncomputable section

variable (I : Deformation)

def forwardHeight (p : ℝ × ℝ) : ℝ := (I.forward (p.1,(0,0,p.2))).2.2
def backwardHeight (p : ℝ × ℝ) : ℝ := (I.backward (p.1,(0,0,p.2))).2.2

theorem stationary (a : ℝ) (ha : a ∈ Icc 0 1) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    I.forwardHeight (a,z) = z := congrArg (fun p : Space ↦ p.2.2) (I.fixed a ha (0,0,z) hz)

theorem leftHeight (a : ℝ) (ha : a ∈ Icc 0 1) (z : ℝ) (hz : z ∈ Icc 0 1) :
    I.backwardHeight (a,I.forwardHeight (a,z)) = z := by
  have eq := I.left_inv a ha (0,0,z) hz
  rw [I.fiberwise a (0,0,z)] at eq
  exact congrArg (fun p : Space ↦ p.2.2) eq

theorem rightHeight (a : ℝ) (ha : a ∈ Icc 0 1) (z : ℝ) (hz : z ∈ Icc 0 1) :
    I.forwardHeight (a,I.backwardHeight (a,z)) = z := by
  have eq := I.right_inv a ha (0,0,z) hz
  rw [I.fiberwise a (I.backward (a,(0,0,z)))] at eq
  exact congrArg (fun p : Space ↦ p.2.2) eq

def sheetMotion (f : ℝ × ℝ → ℝ) (b w : ℝ → ℝ) (p : ℝ × Space) : Space :=
  let x := p.2.1-b p.2.2.2
  let z := f (p.1*w x,p.2.2.2)
  (x+b z,p.2.2.1,z)

theorem sheet_comp (f g : ℝ × ℝ → ℝ) (b w : ℝ → ℝ) (t : ℝ) (p : Space)
    (h : ∀ x, g (t*w x,f (t*w x,p.2.2)) = p.2.2) :
    sheetMotion g b w (t,sheetMotion f b w (t,p)) = p := by
  dsimp only [sheetMotion]
  rw [add_sub_cancel_right,h,sub_add_cancel]

def sheetIsotopy (b w : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w)
    (hm : ∀ x, w x ∈ Icc 0 1) : AmbientIsotopy := by
  have smf : ContDiff ℝ ∞ I.forwardHeight :=
    (I.smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))).snd.snd
  have smg : ContDiff ℝ ∞ I.backwardHeight :=
    (I.smooth_inv.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))).snd.snd
  have sm (f : ℝ × ℝ → ℝ) (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sheetMotion f b w) := by
    unfold sheetMotion
    fun_prop
  have time {t : ℝ} (ht : t ∈ Icc 0 1) (x : ℝ) : t*w x ∈ Icc 0 1 :=
    ⟨mul_nonneg ht.1 (hm x).1,(mul_le_mul_of_nonneg_left (hm x).2 ht.1).trans (by simpa using ht.2)⟩
  exact {
    forward := sheetMotion I.forwardHeight b w
    backward := sheetMotion I.backwardHeight b w
    smooth := sm _ smf
    smooth_inv := sm _ smg
    maps_slab := fun t ht p hp ↦ I.maps_slab _ (time ht _) (x := (0,0,p.2.2)) hp
    inv_maps_slab := fun t ht p hp ↦ I.inv_maps_slab _ (time ht _) (x := (0,0,p.2.2)) hp
    left_inv := fun _ ht p hp ↦ sheet_comp _ _ b w _ p (fun x ↦ I.leftHeight _ (time ht x) _ hp)
    right_inv := fun _ ht p hp ↦ sheet_comp _ _ b w _ p (fun x ↦ I.rightHeight _ (time ht x) _ hp)
    start := fun p hp ↦ by
      dsimp only [sheetMotion,forwardHeight]
      rw [zero_mul,I.start (0,0,p.2.2) hp,sub_add_cancel]
    fixed := fun t ht p hp ↦ by
      dsimp only [sheetMotion]
      rw [I.stationary _ (time ht _) _ hp,sub_add_cancel] }

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    (Q : LateralPlacement G.surface (I.graph H).surface)

/-- The lateral placement of the original input whose right image follows the
height deformation at fixed horizontal distance from the sheet. -/
def pullPlacement : LateralPlacement G.surface H.surface where
  leftShift := Q.leftShift
  rightShift z := Q.rightShift (I.heightMap z) + boundaryOffset s.length t.length z -
    boundaryOffset s.length t.length (I.heightMap z)
  left_smooth := Q.left_smooth
  right_smooth := ((Q.right_smooth.comp I.smooth_heightMap).add (contDiff_boundaryOffset ..)).sub
    ((contDiff_boundaryOffset ..).comp I.smooth_heightMap)
  collars := by
    obtain ⟨a,ha,hlo,hhi⟩ := Q.collars
    obtain ⟨b,hb,h⟩ := I.collared
    have fixed (z) (hz : z < b ∨ 1-b < z) : I.heightMap z = z :=
      congrArg (fun p : Space ↦ p.2.2) ((I.endpoint_eq (0,0,z)).symm.trans (h (0,0,z) hz))
    refine ⟨min a (b/2),lt_min ha (half_pos hb),fun z hz ↦ ?_,fun z hz ↦ ?_⟩
    · rw [fixed z (.inl ((hz.2.trans (min_le_right ..)).trans_lt (half_lt_self hb))),add_sub_cancel_right]
      exact hlo _ ⟨hz.1,hz.2.trans (min_le_left ..)⟩
    · rw [fixed z (.inr (by linarith [hz.1,min_le_right a (b/2)])),add_sub_cancel_right]
      exact hhi _ ⟨by linarith [hz.1,min_le_left a (b/2)],hz.2⟩
  left_side := Q.left_side
  right_side p hp := by
    have hmem : I.endpoint p ∈ (I.graph H).surface.support := by
      change _ ∈ (I.mapPieces H.surface).support
      rw [I.mapPieces_support]
      exact mem_image_of_mem _ hp
    have h := Q.right_side _ hmem
    rw [I.endpoint_eq] at h
    dsimp only [lateralShift] at h ⊢
    linarith only [h]

theorem exists_matching_motion :
    ∃ A : AmbientIsotopy,
      (∀ p ∈ G.surface.support, A.endpoint (lateralShift (I.pullPlacement Q).leftShift p) = lateralShift Q.leftShift p) ∧
      ∀ p ∈ H.surface.support, A.endpoint (lateralShift (I.pullPlacement Q).rightShift p) =
        lateralShift Q.rightShift (I.endpoint p) := by
  let P := I.pullPlacement Q
  let b (z : ℝ) := boundaryOffset s.length t.length z + 1/2
  let gap (p : Space) := (lateralShift P.rightShift p).1-b p.2.2
  have hb : ContDiff ℝ ∞ b := (contDiff_boundaryOffset ..).add contDiff_const
  have cont : Continuous gap := ((contDiff_lateralShift P.right_smooth).continuous.fst).sub
    (hb.continuous.comp (continuous_snd.comp continuous_snd))
  obtain ⟨δ,hδ,bound⟩ := H.surface.isCompact.exists_forall_le' cont.continuousOn
    (fun p hp ↦ sub_pos.mpr (P.right_side p hp))
  let w (x : ℝ) := Real.smoothTransition (x/δ)
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  let A := I.sheetIsotopy b w hb hw (fun x ↦ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)
  refine ⟨A,fun p hp ↦ ?_,fun p hp ↦ ?_⟩
  · have hz : w ((lateralShift P.leftShift p).1-b p.2.2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (P.left_side p hp).le) hδ.le)
    change ((lateralShift P.leftShift p).1-b p.2.2 + b (I.forwardHeight (1*_,p.2.2)),p.2.1,I.forwardHeight (1*_,p.2.2)) = _
    erw [hz,mul_zero]
    have h := congrArg (fun q : Space ↦ q.2.2) (I.start (0,0,p.2.2) (G.surface.in_slab p hp))
    change I.forwardHeight (0,p.2.2) = p.2.2 at h
    rw [h,sub_add_cancel]
    rfl
  · have hz : w (gap p) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (bound p hp))
    change ((lateralShift P.rightShift p).1-b p.2.2+b (I.forwardHeight (1*w (gap p),p.2.2)),p.2.1,
      I.forwardHeight (1*w (gap p),p.2.2)) = _
    have h := congrArg (fun q : Space ↦ q.2.2) (I.endpoint_eq (0,0,p.2.2))
    change I.forwardHeight (1,p.2.2) = I.heightMap p.2.2 at h
    rw [hz,mul_one,h,I.endpoint_eq]
    refine Prod.ext ?_ rfl
    dsimp only [P,pullPlacement,lateralShift,b]
    ring

end

end Turaev94.RibbonGraphs.HeightShift.Deformation
