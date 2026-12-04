/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CupSections
import Turaev94.RibbonGraphs.StripReconstruction.BendIsotopy
public import Turaev94.RibbonGraphs.Soundness.GeometricModels
import Turaev94.RibbonGraphs.Soundness.SingleEvent
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendSlicing
import Turaev94.RibbonGraphs.RealizationProofs.BandBases

/-!
# A single-minimum slice with folded wings

The reparametrized literal cup has exactly one core minimum. Its unchanged
full-width band has a section with at least three components. This rules out
a match to the quadratic model by any height reparametrization, even with
empty side contexts. Its read word still evaluates to the literal cup class.
The folded core has a different endpoint from the quadratic core. Giving
both bands the same change of coordinates produces a match of their charts.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SlicedBend

open Set CategoryTheory StandardProjection
open QuadraticBend (coreHeight depth)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem cup_trace (V : C) (i : Fin (reparamColored (Bend.coloredCup V .bottom).val).surface.bands)
    (t : ℝ) : (reparamColored (Bend.coloredCup V .bottom).val).surface.projectedCore (.inl i) t =
      (3/2 + (119/100)*(1/2)*(2*t-1), coreHeight (119/100) 1 t) := by
  change picture ((reparamBand (Bend.band 1 1 one_ne_zero .bottom)).param (1/2,t)) = _
  rw [core_param]
  dsimp [picture, coreHeight, depth]
  congr 1 <;> ring

private theorem cup_read (V : C) :
    (feature (cup_trace V) (by norm_num) (0 : Fin 1)).read = ⟨_,_,RibbonWord.cup V⟩ := by
  unfold feature
  rw [dite_eq_left (by norm_num : 0 < (119/100 : ℝ))]
  dsimp only [LocalFeature.read]
  have ht := congrArg Prod.fst (tangent_eq (cup_trace V) (0 : Fin 1) ⟨1/2, by norm_num⟩)
  have hd : (reparamColored (Bend.coloredCup V .bottom).val).surface.direction (.inl (0 : Fin 1)) = 1 := rfl
  have pos : 0 < (reparamColored (Bend.coloredCup V .bottom).val).surface.direction (.inl (0 : Fin 1)) *
      ((reparamColored (Bend.coloredCup V .bottom).val).surface.tangent (center (0 : Fin 1))).1 := by
    erw [hd, ht]
    norm_num
  erw [ite_eq_left pos]
  rfl

private noncomputable def foldedCupSlicing (V : C) :
    SlicedProjection (projection (cup_trace V) (by norm_num) rfl rfl rfl
      (fun _ ↦ reparam_blackboard 1 1 one_ne_zero .bottom)) := by
  have pos : (0:ℝ) < 119/100 := by norm_num
  let F := feature (cup_trace V) pos.ne' (0 : Fin 1)
  exact SlicedProjection.ofSingleRead
    (projection_isGeneric (cup_trace V) pos.ne' (0 : Fin 1) rfl rfl rfl
      (fun _ ↦ reparam_blackboard 1 1 one_ne_zero .bottom))
    F (feature_context (cup_trace V) pos.ne' (0 : Fin 1) rfl)
    (event_eq_extremum (cup_trace V) pos.ne' (0 : Fin 1) rfl rfl rfl) _ (cup_read V)

/-- A complete single-minimum slicing on the original full-width literal cup support. -/
theorem exists_single_minimum_slicing (V : C) :
    ∃ (D : StandardProjection (reparamColored (Bend.coloredCup V .bottom).val))
      (d : D.SlicedProjection) (p : (reparamColored (Bend.coloredCup V .bottom).val).surface.CorePoint),
      d.slices.events = [.minimum p] := by
  have pos : (0:ℝ) < 119/100 := by norm_num
  let F := feature (cup_trace V) pos.ne' (0 : Fin 1)
  let d := foldedCupSlicing V
  refine ⟨_,d,center (0 : Fin 1),?_⟩
  change (Slices.castBoundary _ _ (Slices.step _ (.vertical _))).events = _
  erw [Slices.events_castBoundary]
  change [F.event] = _
  simp only [F,feature,dite_eq_left pos,LocalFeature.event]

/-- Every slicing of the reparametrized full-width cup evaluates to the literal
cup class, including the slicing with a single core minimum. -/
theorem realization_eq_evalInGeom_foldedCup (M : RibbonGraphCategoryData C) (V : C)
    {D : StandardProjection (reparamColored (Bend.coloredCup V .bottom).val)} (d : D.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      RibbonWord.evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  rw [d.readWord_eq (foldedCupSlicing V)]
  have pos : (0:ℝ) < 119/100 := by norm_num
  have word := SlicedProjection.evalInGeom_ofSingleRead (R := RibbonGraphCat C) (fun s ↦ s)
    M.same M.append M.unit (fun s ↦ (M.unitors s).1) (fun s ↦ (M.unitors s).2)
    (projection_isGeneric (cup_trace V) pos.ne' (0 : Fin 1) rfl rfl rfl
      (fun _ ↦ reparam_blackboard 1 1 one_ne_zero .bottom))
    _ (feature_context (cup_trace V) pos.ne' (0 : Fin 1) rfl)
    (event_eq_extremum (cup_trace V) pos.ne' (0 : Fin 1) rfl rfl rfl) _ (cup_read V)
  exact (congrArg (cast (M.same _ _).symm) (reparam_isotopyClass (Bend.coloredCup V .bottom).val)).trans word.symm

private theorem inverse_height (J : AmbientIsotopy) (φ : ℝ ≃ ℝ)
    (height : ∀ p ∈ slab, (J.endpoint p).2.2 = φ p.2.2) (p : Space) (hp : p ∈ slab) :
    (J.symm.endpoint p).2.2 = φ.symm p.2.2 := by
  have h := height _ (J.inv_maps_slab 1 ⟨zero_le_one,le_rfl⟩ hp)
  change (J.endpoint (J.symm.endpoint p)).2.2 = φ (J.symm.endpoint p).2.2 at h
  rw [show J.endpoint (J.symm.endpoint p) = p from J.right_inv 1 ⟨zero_le_one,le_rfl⟩ _ hp] at h
  exact φ.eq_symm_apply.mpr h.symm

/-- A height diffeomorphism followed by a level-preserving isotopy cannot
carry the folded single-minimum cup to the quadratic cup. -/
theorem isEmpty_matching_quadraticCup_of_height (V : C)
    (J : AmbientIsotopy) (φ : ℝ ≃ ℝ) (top : φ 1 = 1)
    (height : ∀ p ∈ slab, (J.endpoint p).2.2 = φ p.2.2) :
    IsEmpty (ColoredMatching J (reparamColored (Bend.coloredCup V .bottom).val) (QuadraticBend.coloredCup V).val) := by
  refine ⟨fun m ↦ QuadraticBend.not_maps_cup_of_height J.symm.differentiable_endpoint.continuous.continuousOn
    φ.symm.injective (φ.symm_apply_eq.mpr top.symm) (fun p hp ↦ inverse_height J φ height p ?_)
    ((m.symm.image_band_support (0 : Fin 1)).trans (support_reparam _))⟩
  exact ⟨(by norm_num : (0:ℝ) ≤ 7/10).trans (QuadraticBend.height_bounds .bottom hp).1,
    (QuadraticBend.height_bounds .bottom hp).2⟩

/-- Even after placing empty vertical tangles on either side, the quadratic
model cannot be reached from this single-minimum surface by matching levels. -/
theorem isEmpty_matching_quadraticCup_contexts_of_height (V : C)
    {L K : ColoredRibbonSurface C [] [.down V,.up V]}
    (left : IsJuxtaposition (verticalTangle []).val (QuadraticBend.coloredCup V).val L)
    (right : IsJuxtaposition L (verticalTangle []).val K)
    (J : AmbientIsotopy) (φ : ℝ ≃ ℝ) (top : φ 1 = 1)
    (height : ∀ p ∈ slab, (J.endpoint p).2.2 = φ p.2.2) :
    IsEmpty (ColoredMatching J (reparamColored (Bend.coloredCup V .bottom).val) K) := by
  obtain ⟨A⟩ := left
  obtain ⟨B⟩ := right
  refine ⟨fun m ↦ ?_⟩
  let i := A.bands (.inr (0 : Fin 1))
  let j := B.bands (.inl i)
  let f := lateralShift A.placement.rightShift
  let g := lateralShift B.placement.leftShift
  have first : f '' (QuadraticBend.cupBand .bottom).support = (L.surface.band i).support := by
    rw [SmoothPatch.support,SmoothPatch.support,image_image]
    exact image_congr (fun q hq ↦ (A.right.band (0 : Fin 1) q hq).symm)
  have second : g '' (L.surface.band i).support = (K.surface.band j).support := by
    rw [SmoothPatch.support,SmoothPatch.support,image_image]
    exact image_congr (fun q hq ↦ (B.left.band i q hq).symm)
  have last : J.symm.endpoint '' (K.surface.band j).support = (Bend.cupBand .bottom).support :=
    (m.symm.image_band_support j).trans (support_reparam _)
  have cont := J.symm.differentiable_endpoint.continuous.comp
    ((contDiff_lateralShift B.placement.left_smooth).continuous.comp
      (contDiff_lateralShift A.placement.right_smooth).continuous)
  apply QuadraticBend.not_maps_cup_of_height (F := J.symm.endpoint ∘ g ∘ f) cont.continuousOn
    (φ := φ.symm) φ.symm.injective (φ.symm_apply_eq.mpr top.symm) _ _
  · intro p hp
    have hs : g (f p) ∈ slab := ⟨(by norm_num : (0:ℝ) ≤ 7/10).trans
      (QuadraticBend.height_bounds .bottom hp).1,(QuadraticBend.height_bounds .bottom hp).2⟩
    exact inverse_height J φ height _ hs
  · rw [image_comp,image_comp,first,second,last]

/-- The folded cup has a core endpoint outside the quadratic core. Every ambient
isotopy fixing the boundary planes fixes this point throughout the motion. -/
theorem not_mapsTo_core_quadraticCup (I : AmbientIsotopy) (V : C) :
    ¬ MapsTo I.endpoint
      (((reparamColored (Bend.coloredCup V .bottom).val).surface.band (0 : Fin 1)).core)
      (((QuadraticBend.coloredCup V).val.surface.band (0 : Fin 1)).core) := by
  let p : Space := (181/200,0,1)
  have src : p ∈ ((reparamColored (Bend.coloredCup V .bottom).val).surface.band (0 : Fin 1)).core := by
    refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    change (reparamBand (Bend.band 1 1 one_ne_zero .bottom)).param (1/2,0) = _
    rw [core_param]
    norm_num [p]
  intro move
  have stay : I.endpoint p = p := I.fixed 1 (right_mem_Icc.mpr zero_le_one) p (.inr rfl)
  obtain ⟨t,_,eq⟩ := stay ▸ move src
  change QuadraticBend.point 1 1 (1/2,t) = p at eq
  have hx := congrArg Prod.fst eq
  change 3/2 + 1*Bend.radial (1/2)*QuadraticBend.horizontal t = 181/200 at hx
  norm_num [Bend.radial, QuadraticBend.horizontal, crossingTime] at hx
  linarith only [hx, Real.smoothTransition.nonneg (2*t-1/2)]

/-- Giving the quadratic cup the folded cup's transverse coordinates makes the
entire parametrized ribbons match by a relative ambient isotopy. -/
theorem exists_isotopy_reparamCup_chart (V : C) :
    ∃ I : AmbientIsotopy, EqOn
      (I.endpoint ∘ ((reparamColored (Bend.coloredCup V .bottom).val).surface.band (0 : Fin 1)).param)
      ((reparamColored (QuadraticBend.coloredCup V).val).surface.band (0 : Fin 1)).param unitSquare := by
  obtain ⟨J,matchChart⟩ := QuadraticBend.exists_isotopy_cup_chart
  refine ⟨J.symm,fun p hp ↦ ?_⟩
  have hc := coordinates_mem hp
  change J.backward (1,Bend.param 1 1 (coordinates p)) = QuadraticBend.point 1 1 (coordinates p)
  rw [← matchChart hc]
  apply J.left_inv 1 (right_mem_Icc.mpr zero_le_one)
  let S := (QuadraticBend.coloredCup V).val.surface
  exact S.in_slab _ (.inl (.inl (mem_iUnion.mpr ⟨(0 : Fin 1),mem_image_of_mem _ hc⟩)))

end Turaev94.RibbonGraphs.SlicedBend
