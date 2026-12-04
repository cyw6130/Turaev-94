/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.YangBaxterIsotopy
public import Turaev94.RibbonGraphs.Soundness.YangBaxterBlock

/-!
# Soundness of the Yang–Baxter word relation

Cut each staged braid at the two binary stacking heights. In each of the
three rescaled strips the crossing has positive relative depth, and the
ordinary strand occupies the remaining slot. The isotopy between the two
staged braids therefore identifies the evaluations of the two braid words.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint.Exchange

open Set Filter CategoryTheory HeightStrip RibbonWord SignedColor
open scoped Topology

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem collars (r : Bool) (a b c : SignedColor C) (j : Fin 4) :
    HasBandCollar (surface r a b c).surface (stackFace j) (faceSlot r j) := by
  have near : ∀ᶠ z in 𝓝[Icc 0 1] (stackFace j),
      ∀ i, position r i z = slot r j i + 9/10 ∧ liftHeight z = 0 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    fin_cases j
    · filter_upwards [gt_mem_nhds (show stackFace 0 < 1/8 by norm_num [stackFace])] with z hz
      exact fun i ↦ bottom r i hz.le
    · filter_upwards [Ioo_mem_nhds (show 3/8 < stackFace 1 by norm_num [stackFace])
        (show stackFace 1 < 9/16 by norm_num [stackFace])] with z hz
      have a₀ : time 0 z = 1 := crossingTime_top (by linarith [hz.1])
      have a₁ : time 1 z = 0 := crossingTime_bottom (by linarith [hz.2])
      have a₂ : time 2 z = 0 := crossingTime_bottom (by linarith [hz.2])
      intro i
      simp [position,liftHeight,a₀,a₁,a₂]
      ring
    · filter_upwards [Ioo_mem_nhds (show 11/16 < stackFace 2 by norm_num [stackFace])
        (show stackFace 2 < 13/16 by norm_num [stackFace])] with z hz
      have a₀ : time 0 z = 1 := crossingTime_top (by linarith [hz.1])
      have a₁ : time 1 z = 1 := crossingTime_top (by linarith [hz.1])
      have a₂ : time 2 z = 0 := crossingTime_bottom (by linarith [hz.2])
      intro i
      simp [position,liftHeight,a₀,a₁,a₂]
      ring
    · filter_upwards [lt_mem_nhds (show 15/16 < stackFace 3 by norm_num [stackFace])] with z hz
      exact fun i ↦ top r i hz.le
  filter_upwards [near] with z hz
  intro i u _
  change Fin 3 at i
  rw [chart r a b c i,rectangleParam_apply,(hz i).1,(hz i).2,mul_zero]
  refine Prod.ext ?_ rfl
  change slot r j i + 9/10 + u/5 = slot r j i + 1 - 1/10 + u/5
  ring

private abbrev colors (r : Bool) (j : Fin 4) (U V W : C) :=
  faceColors r j (down U) (down V) (down W)

private def cut (r : Bool) (U V W : C) (j : Fin 4) :
    ColoredCut (surface r (down U) (down V) (down W)) (stackFace j) (colors r j U V W) where
  slot := (faceSlot r j).trans (finCongr (by simp [colors,faceColors]))
  collar := collars r _ _ _ j
  color i := by
    change Fin 3 at i
    cases r <;> fin_cases j <;> fin_cases i <;> rfl

private def stageWord (r : Bool) (k : Fin 3) (U V W : C) :
    RibbonWord (colors r k.castSucc U V W) (colors r k.succ U V W) :=
  match r, k with
  | false, 0 => blockWord U V W false
  | false, 1 => blockWord V U W true
  | false, 2 => blockWord V W U false
  | true, 0 => blockWord U V W true
  | true, 1 => blockWord U W V false
  | true, 2 => blockWord W U V true

private def label (r : Bool) (k i : Fin 3) : ℝ := ((faceSlot r k.castSucc).symm i).val

private theorem edge_eq (r : Bool) (k i : Fin 3) (t : ℝ) :
    edge r k ((faceSlot r k.castSucc).symm i) t =
      i.val + 9/10 + delta (onLeft r k) i*t := by
  cases r <;> fin_cases k <;> fin_cases i <;>
    norm_num [edge,slot,faceSlot,onLeft,delta,first,second,Equiv.swap_apply_def,Fin.rev]

private theorem model_stage (r : Bool) (k : Fin 3) (U V W : C)
    {G : ColoredRibbonSurface C (colors r k.castSucc U V W) (colors r k.succ U V W)}
    (e : Fin 3 ≃ Fin G.surface.bands) (ha : G.surface.annuli = 0) (hc : G.surface.coupons = 0)
    (color : ∀ i, G.bandColor (e i) = ![U,V,W] i)
    (dir : ∀ i, (G.surface.band (e i)).start = .top)
    (charts : ∀ i u z, (u,z) ∈ unitSquare → (G.surface.band (e i)).param (u,z) =
      (edge r k i (crossingTime z) + u/5,i.val * (crossingTime z*(1-crossingTime z)),z)) :
    GeometricModel (stageWord r k U V W) G := by
  let p := (faceSlot r k.castSucc).symm
  have hchart (i : Fin 3) (u z : ℝ) (hu : (u,z) ∈ unitSquare) :
      (G.surface.band ((p.trans e) i)).param (u,z) =
        blockChart (onLeft r k) (label r k) i u z := by
    rw [Equiv.trans_apply,charts _ u z hu,edge_eq]
    rfl
  cases r <;> fin_cases k
  · exact geometricModel_block U V W false (label false 0) (by
      norm_num [label,first,second,faceSlot,Equiv.swap_apply_def])
      (G := G) (p.trans e) ha hc (by intro i; rw [Equiv.trans_apply,color]; fin_cases i <;> rfl) (fun i ↦ dir (p i)) hchart
  · exact geometricModel_block V U W true (label false 1) (by
      norm_num [label,first,second,faceSlot,Equiv.swap_apply_def])
      (G := G) (p.trans e) ha hc (by intro i; rw [Equiv.trans_apply,color]; fin_cases i <;> rfl) (fun i ↦ dir (p i)) hchart
  · exact geometricModel_block V W U false (label false 2) (by
      norm_num [label,first,second,faceSlot,Equiv.swap_apply_def])
      (G := G) (p.trans e) ha hc (by intro i; rw [Equiv.trans_apply,color]; fin_cases i <;> rfl) (fun i ↦ dir (p i)) hchart
  · exact geometricModel_block U V W true (label true 0) (by
      norm_num [label,first,second,faceSlot,Equiv.swap_apply_def])
      (G := G) (p.trans e) ha hc (by intro i; rw [Equiv.trans_apply,color]; fin_cases i <;> rfl) (fun i ↦ dir (p i)) hchart
  · exact geometricModel_block U W V false (label true 1) (by
      norm_num [label,first,second,faceSlot,Equiv.swap_apply_def])
      (G := G) (p.trans e) ha hc (by intro i; rw [Equiv.trans_apply,color]; fin_cases i <;> rfl) (fun i ↦ dir (p i)) hchart
  · exact geometricModel_block W U V true (label true 2) (by
      norm_num [label,first,second,faceSlot,Equiv.swap_apply_def])
      (G := G) (p.trans e) ha hc (by intro i; rw [Equiv.trans_apply,color]; fin_cases i <;> rfl) (fun i ↦ dir (p i)) hchart

private def rescale : Fin 3 → ℝ → ℝ
  | 0, z => (half .bottom).height z
  | 1, z => (half .top).height ((half .bottom).height z)
  | 2, z => (half .top).height ((half .top).height z)

private theorem stage_coordinates (r : Bool) (k i : Fin 3) {z : ℝ} (hz : z ∈ Icc 0 1) :
    position r i (rescale k z) = edge r k i (crossingTime z) ∧
      liftHeight (rescale k z) = crossingTime z*(1-crossingTime z) := by
  have mem : rescale k z ∈ slabInterval k := by
    fin_cases k <;> norm_num [rescale,half,height,slabInterval] <;> (try constructor) <;> linarith [hz.1,hz.2]
  have ht : time k (rescale k z) = crossingTime z := by
    fin_cases k <;> simp only [time,rescale,half,height] <;> congr 1 <;> ring
  simpa only [ht] using at_stage r k i _ mem

/-- A geometric model of each side of I.(3.2.a) with its three crossings in successive strips. -/
theorem geometricModel_braidTriple (r : Bool) (U V W : C) :
    GeometricModel (braidTriple r U V W) (surface r (down U) (down V) (down W)) := by
  let G := surface r (down U) (down V) (down W)
  have ht (i : Fin G.surface.bands) (p : ℝ × ℝ) (_ : p ∈ unitSquare) :
      ((G.surface.band i).param p).2.2 = p.2 := congrArg (fun q : Space ↦ q.2.2)
        (chart r _ _ _ i p.1 p.2)
  let U' := (betweenCuts G ht (half .top) (cut r U V W 1) (cut r U V W 3)).val
  have uh := betweenCuts_height G ht (half .top) (cut r U V W 1) (cut r U V W 3)
  let restrict {w z} (f : ColoredCut G ((half .top).height z) w) : ColoredCut U' z w :=
    ColoredCut.restrict G ht (half .top) (cut r U V W 1) (cut r U V W 3) z f
  let lo : ColoredCut U' 0 (colors r 1 U V W) :=
    restrict (by simpa [half,height,stackFace] using cut r U V W 1)
  let mi : ColoredCut U' (1/2) (colors r 2 U V W) :=
    restrict (by convert cut r U V W 2 using 1; norm_num [half,height,stackFace])
  let hi : ColoredCut U' 1 (colors r 3 U V W) :=
    restrict (by simpa [half,height,stackFace] using cut r U V W 3)
  have S := stackedHalves G ht (cut r U V W 0) (cut r U V W 1) (cut r U V W 3) rfl rfl
  have T := stackedHalves U' uh lo mi hi rfl rfl
  have models : GeometricModel ((stageWord r 0 U V W).comp
      ((stageWord r 1 U V W).comp (stageWord r 2 U V W))) G := by
    apply GeometricModel.comp _ (GeometricModel.comp _ _ ⟨T⟩) ⟨S⟩
    all_goals
      apply model_stage _ _ _ _ _ (Equiv.refl _) rfl rfl
        (fun i ↦ by change Fin 3 at i; fin_cases i <;> rfl)
        (fun i ↦ by change Fin 3 at i; fin_cases i <;> rfl)
      intro i u z hp
    · change (half .bottom).normalize ((G.surface.band i).param (u,rescale 0 z)) = _
      rw [chart r _ _ _ i, (stage_coordinates r 0 i hp.2).1,(stage_coordinates r 0 i hp.2).2]
      exact Prod.ext rfl (Prod.ext rfl ((half .bottom).unitHeight_height z))
    · change (half .bottom).normalize ((half .top).normalize ((G.surface.band i).param (u,rescale 1 z))) = _
      rw [chart r _ _ _ i,(stage_coordinates r 1 i hp.2).1,(stage_coordinates r 1 i hp.2).2]
      exact Prod.ext rfl (Prod.ext rfl (by simp only [HeightStrip.normalize,rescale,unitHeight_height]))
    · change (half .top).normalize ((half .top).normalize ((G.surface.band i).param (u,rescale 2 z))) = _
      rw [chart r _ _ _ i,(stage_coordinates r 2 i hp.2).1,(stage_coordinates r 2 i hp.2).2]
      exact Prod.ext rfl (Prod.ext rfl (by simp only [HeightStrip.normalize,rescale,unitHeight_height]))
  cases r <;> exact models

/-- The Yang–Baxter relation preserves geometric evaluation. -/
theorem _root_.Turaev94.RibbonWord.evalInGeom_yangBaxter (M : RibbonGraphCategoryData C) (U V W : C) :
    letI := M.category
    letI := M.monoidal
    let eval := @evalInGeom C _ _ _ (RibbonGraphCat C) _ _ (fun s ↦ s) M.same M.append
    eval (braidTriple true U V W) = eval (braidTriple false U V W) := by
  have m := GeometricModel.isotopy (geometricModel_braidTriple true U V W)
    (ambientIsotopic (down U) (down V) (down W))
  exact (m.evalInGeom_eq M).trans ((geometricModel_braidTriple false U V W).evalInGeom_eq M).symm

end

end Turaev94.RibbonGraphs.TriplePoint.Exchange
