/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.AlignedSlicing
public import Turaev94.RibbonGraphs.StripReconstruction.BendIsotopy
public import Turaev94.RibbonGraphs.StripReconstruction.ContextCores
public import Turaev94.RibbonGraphs.StripReconstruction.CoreEnds
public import Turaev94.RibbonGraphs.StripReconstruction.CoreInterpolation
public import Turaev94.RibbonGraphs.StripReconstruction.CouponHeights
public import Turaev94.RibbonGraphs.StripReconstruction.CutBands
public import Turaev94.RibbonGraphs.StripReconstruction.CutCollars
public import Turaev94.RibbonGraphs.StripReconstruction.CutComponents
public import Turaev94.RibbonGraphs.StripReconstruction.CutMidplane
public import Turaev94.RibbonGraphs.StripReconstruction.CutWords
public import Turaev94.RibbonGraphs.StripReconstruction.ExtremumCores
public import Turaev94.RibbonGraphs.StripReconstruction.FoldedCup
public import Turaev94.RibbonGraphs.StripReconstruction.HorizontalBands
public import Turaev94.RibbonGraphs.StripReconstruction.RetimedCoupon
public import Turaev94.RibbonGraphs.StripReconstruction.ScalarCoupon
public import Turaev94.RibbonGraphs.StripReconstruction.SingleEventHeights
public import Turaev94.RibbonGraphs.StripReconstruction.VerticalContexts
import Turaev94.RibbonGraphs.Soundness.EventFree
import Turaev94.RibbonGraphs.Soundness.SingleEvent
import Turaev94.RibbonGraphs.Soundness.CrossingDepth
import Turaev94.RibbonGraphs.RealizationProofs.Elementary
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Geometric reconstruction of sliced strips

With no external boundary, a strip with at most one event is either empty or
contains a single flat coupon. The isotopy carrying it to its model can
change the height of both coupon bases. For an elementary coupon with any
boundary words, retiming preserves the evaluation of every complete slicing.
The same evaluation equality holds for retimed X and Z crossings flanked by
vertical tangles and both positive quadratic bends with vertical neighbors.
Simultaneous narrowing and depth flattening yield a complete slicing whose
full surface is a union of smooth planar graphs in width and height in the
internal cut slabs. A relative ambient isotopy straightens all these sections
to the standard boundary intervals on smaller slabs. The straightened surface
admits a slicing with the same read word and midpoint-aligned free core
endpoints. A selected cut can be retimed to the stacking plane. Its two
slice lists meet at the colors of the actual cut and their evaluations compose.
An event-free strip has ordered smooth core graphs, and the reconstruction
equality holds for all event-free braids of moving horizontal intervals.
On a single-extremum band, strict monotonicity on either side gives the two
branches of its core.
A reparametrized literal cup has one nondegenerate core minimum and a
horizontal section with at least three components.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open CategoryTheory RibbonWord

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The realization of every sliced projection has a representative with standard
internal cut collars and centered free ends, carrying the original literal word. -/
theorem exists_aligned_sliced_cut_collars {s t : List (SignedColor C)}
    {G : ColoredRibbonSurface C s t} {D : StandardProjection G} (d : D.SlicedProjection) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection)
      (η : ℝ) (N : d.CutIndex → ℕ) (e : (i : d.CutIndex) → Fin (N i) ≃ d.CutBranch i),
      v.realization = d.realization ∧ v.readWord = d.readWord ∧
      v.eventExtents = d.eventExtents ∧ 0 < η ∧
      (∀ i, StrictMono (fun j ↦ (G.surface.location (e i j).val).1) ∧
        ∀ z, |z-d.cutHeight i| ≤ η → {p ∈ H.surface.support | p.2.2 = z} =
          ⋃ j : Fin (N i), standardInterval j z) ∧
      ∀ (plane : Base) (i : Fin (plane.slots s.length t.length)),
        let endpt := H.surface.freeEnd plane i
        (H.surface.band endpt.1).param (1/2,endpt.2.coordinate) = ((i.val : ℝ)+1,0,plane.coordinate) := by
  obtain ⟨K,P,u,η,N,e,read,extent,iso,pos,collars⟩ := d.exists_sliced_standard_cut_collars
  obtain ⟨H,E,v,support,matching,word,levels,ends⟩ := u.exists_slicing_aligned_free_ends
  have aligned : AmbientIsotopic K H := ⟨AmbientIsotopy.refl,matching⟩
  exact ⟨H,E,v,η,N,e,(iso.isotopyClass_eq.trans aligned.isotopyClass_eq).symm,word.trans read,
    levels.trans extent,pos,support ▸ collars,ends⟩

/-- The selected internal cut can be placed at the geometric stacking plane. Its
entire two-sided collar consists of standard intervals, and the free core endpoints
stay centered. The heights of the events record which ones belong to each half. -/
theorem exists_sliced_midplane_cut_collar {s t : List (SignedColor C)}
    {G : ColoredRibbonSurface C s t} {D : StandardProjection G} (d : D.SlicedProjection)
    (i : d.CutIndex) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection)
      (j : v.CutIndex) (n : ℕ) (_ : Fin n ≃ d.CutBranch i) (ε : ℝ),
      v.realization = d.realization ∧ v.readWord = d.readWord ∧
      j.val = i.val ∧ v.cutHeight j = 1/2 ∧
      v.eventExtents = d.eventExtents.map
        (fun p ↦ ((1+p.1-d.cutHeight i)/2, (1+p.2-d.cutHeight i)/2)) ∧
      0 < ε ∧ (∀ z, |z-1/2| ≤ ε → {p ∈ H.surface.support | p.2.2 = z} =
        ⋃ k : Fin n, standardInterval k z) ∧
      ∀ (plane : Base) (k : Fin (plane.slots s.length t.length)),
        let a := H.surface.freeEnd plane k
        (H.surface.band a.1).param (1/2,a.2.coordinate) = ((k.val : ℝ)+1,0,plane.coordinate) := by
  obtain ⟨K,P,u,η,N,e,realized,word,extents,pos,sections,ends⟩ := d.exists_aligned_sliced_cut_collars
  obtain ⟨I,v,half,rv,wv,levels⟩ := u.exists_retimed_midplane
    (d.cutGap_subset_interior i (d.cutHeight_mem_cutGap i))
  rw [extents] at levels
  obtain ⟨ε,hε,collar⟩ := I.exists_standard_collar pos (sections i).2
  rw [half] at collar
  have len := congrArg List.length levels
  simp only [eventExtents, List.length_map] at len
  let j : v.CutIndex := ⟨i.val, len.symm ▸ i.isLt⟩
  refine ⟨_,_,v,j,N i,e i,ε,rv.trans realized,wv.trans word,rfl,?_,levels,hε,collar,?_⟩
  · have hi := i.isLt
    have eqAt (k : ℕ) (hk : k < d.slices.events.length) := List.getElem_of_eq levels
      (i := k) (by simpa only [eventExtents,List.length_map,len] using hk)
    have lo := congrArg Prod.snd (eqAt i.val (by omega))
    have up := congrArg Prod.fst (eqAt (i.val+1) (by omega))
    simp only [eventExtents,List.getElem_map] at lo up
    unfold cutHeight
    dsimp only [j]
    rw [lo,up]
    unfold cutHeight
    ring
  · intro plane k
    let a := K.surface.freeEnd plane k
    change I.endpoint ((K.surface.band a.1).param (1/2,a.2.coordinate)) = _
    rw [ends plane k]
    apply I.fixed 1 ⟨zero_le_one,le_rfl⟩
    cases plane <;> first | exact .inl rfl | exact .inr rfl

private theorem readWord_heq_id_of_events_eq_nil {s t a b : List (SignedColor C)}
    {G : ColoredRibbonSurface C s t} {D : StandardProjection G} (S : Slices D a b)
    (h : S.events = []) : HEq S.readWord (RibbonWord.id a) := by
  cases S with
  | vertical => rfl
  | step => cases h

/-- At empty boundary, the categorical realization agrees with the evaluation of the
literal read word for every complete slicing with at most one event. -/
theorem realization_eq_evalInGeom_of_closed_length_le_one (M : RibbonGraphCategoryData C)
    {G : ColoredRibbonSurface C [] []} {D : StandardProjection G} (d : D.SlicedProjection)
    (h : d.slices.events.length ≤ 1) :
    letI := M.category
    letI := M.monoidal
    cast (M.same [] []).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  rcases Nat.eq_zero_or_pos d.slices.events.length with empty | pos
  · have nil := List.length_eq_zero_iff.mp empty
    have word : d.readWord = .id [] := eq_of_heq (readWord_heq_id_of_events_eq_nil d.slices nil)
    rw [word, d.realization_eq_empty_of_events_eq_nil nil]
    exact M.vertical []
  · exact d.realization_eq_evalInGeom_of_closed_single M (le_antisymm h pos)

/-- Every complete slicing of the actual vertical representative realizes the identity. -/
theorem realization_eq_evalInGeom_vertical (M : RibbonGraphCategoryData C) (s : List (SignedColor C))
    {D : StandardProjection (verticalTangle s).val} (d : D.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same s s).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  rw [d.readWord_eq (verticalSlicing s), verticalSlicing_readWord]
  exact M.vertical s

/-- A collared retiming which transports the coupon center cuts preserves
the reconstruction equality for all complete slicings of the two surfaces. -/
theorem realization_eq_evalInGeom_height_iff (M : RibbonGraphCategoryData C)
    {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
    (d : D.SlicedProjection) (I : HeightShift.Deformation) (centers : I.PreservesCouponCenters G D)
    {E : StandardProjection (I.graph G)} (e : E.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same s t).symm e.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append e.readWord ↔
    cast (M.same s t).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  obtain ⟨n,_,word⟩ := I.exists_slicing G D centers d
  have same : d.realization = e.realization := (I.ambientIsotopic_mapColoredSurface G I.collared).isotopyClass_eq
  rw [← same,e.readWord_eq n,word]

/-- The reconstruction equality for a crossing of type X or Z at any nonzero
depth, after any collared height diffeomorphism. -/
theorem realization_eq_evalInGeom_retimed_crossing (M : RibbonGraphCategoryData C)
    (V : C) (b : SignedColor C) (x : ℝ) (hx : x ≠ 0) (I : HeightShift.Deformation)
    {E : StandardProjection (I.graph (crossingTangle x hx (.down V) b).val)} (e : E.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm e.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append e.readWord := by
  let := M.category
  let := M.monoidal
  let d := Crossing.slicing x hx (.down V) b
  apply (d.realization_eq_evalInGeom_height_iff M I (fun q ↦ q.elim0) e).mpr
  rw [Crossing.evalInGeom_readWord (R := RibbonGraphCat C) (fun s ↦ s)
    M.same M.append M.unit (fun s ↦ (M.unitors s).1) (fun s ↦ (M.unitors s).2)]
  let j := Crossing.signOfDepth x
  have classEq := Crossing.isotopyClass_eq_of_signOfDepth_eq (hd := hx)
    (he := Crossing.signedDepth_ne_zero j) (Crossing.signOfDepth_signedDepth j).symm (.down V) b
  apply (congrArg (cast (M.same _ _).symm) classEq).trans
  change _ = evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append (crossing j (.down V) b)
  cases j <;> cases b <;> rfl

/-- For every slicing of the quadratic cup, reconstruction is equivalent to an
unrestricted ambient matching with the literal cup. The two full-width bands
have different horizontal sections. -/
theorem realization_eq_evalInGeom_quadraticCup_iff (M : RibbonGraphCategoryData C) (V : C)
    {D : StandardProjection (QuadraticBend.coloredCup V).val} (d : D.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord ↔
        AmbientIsotopic (QuadraticBend.coloredCup V).val (Bend.coloredCup V .bottom).val := by
  let := M.category
  let := M.monoidal
  rw [d.readWord_eq (QuadraticBend.cupSlicing V)]
  have word := SlicedProjection.evalInGeom_ofSingleRead (R := RibbonGraphCat C) (fun s ↦ s)
    M.same M.append M.unit (fun s ↦ (M.unitors s).1) (fun s ↦ (M.unitors s).2)
    (QuadraticBend.projection_isGeneric (QuadraticBend.cup_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl)
    _ (QuadraticBend.feature_context (QuadraticBend.cup_chart V) one_ne_zero (0 : Fin 1) rfl)
    (QuadraticBend.event_eq_extremum (QuadraticBend.cup_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl)
    _ (QuadraticBend.cup_feature_read V)
  erw [word]
  change cast (M.same _ _).symm (QuadraticBend.coloredCup V).val.isotopyClass =
    cast (M.same _ _).symm (Bend.coloredCup V .bottom).val.isotopyClass ↔ _
  erw [cast_inj]
  exact (QuadraticBend.coloredCup V).val.isotopyClass_eq_iff _

/-- Every complete slicing of the quadratic positive cup evaluates to its
relative ambient isotopy class. -/
theorem realization_eq_evalInGeom_quadraticCup (M : RibbonGraphCategoryData C) (V : C)
    {D : StandardProjection (QuadraticBend.coloredCup V).val} (d : D.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord :=
  (d.realization_eq_evalInGeom_quadraticCup_iff M V).mpr (QuadraticBend.ambientIsotopic_cup V)

/-- Every complete slicing of the quadratic positive cap evaluates to its
relative ambient isotopy class. -/
theorem realization_eq_evalInGeom_quadraticCap (M : RibbonGraphCategoryData C) (V : C)
    {D : StandardProjection (QuadraticBend.coloredCap V).val} (d : D.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  rw [d.readWord_eq (QuadraticBend.capSlicing V)]
  have word := SlicedProjection.evalInGeom_ofSingleRead (R := RibbonGraphCat C) (fun s ↦ s)
    M.same M.append M.unit (fun s ↦ (M.unitors s).1) (fun s ↦ (M.unitors s).2)
    (QuadraticBend.projection_isGeneric (QuadraticBend.cap_chart V) (neg_ne_zero.mpr one_ne_zero)
      (0 : Fin 1) rfl rfl rfl)
    _ (QuadraticBend.feature_context (QuadraticBend.cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl)
    (QuadraticBend.event_eq_extremum (QuadraticBend.cap_chart V) (neg_ne_zero.mpr one_ne_zero)
      (0 : Fin 1) rfl rfl rfl) _ (QuadraticBend.cap_feature_read V)
  exact (congrArg (cast (M.same _ _).symm) (QuadraticBend.ambientIsotopic_cap V).isotopyClass_eq).trans word.symm

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
