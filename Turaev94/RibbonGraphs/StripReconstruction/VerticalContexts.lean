/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BendIsotopy
public import Turaev94.RibbonGraphs.Soundness.GeometricModels
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSlicing
public import Turaev94.RibbonGraphs.RealizationProofs.Elementary
import Turaev94.RibbonGraphs.RealizationProofs.SlicedNeighbors
import Turaev94.RibbonGraphs.RealizationProofs.SlicedTensor
import Turaev94.RibbonGraphs.Soundness.CrossingDepth
import Turaev94.RibbonGraphs.Soundness.RegularCuts
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Geometric evaluation of single features with vertical neighbors

At the central height of a feature each vertical neighbor contributes its
prescribed signed color. Transporting the feature through the two placements
identifies the literal read word, including the terminal identity slice.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set CategoryTheory RibbonWord

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ordered fiber of a vertical tangle at any slab height has its given colors. -/
theorem exists_vertical_cut (s : List (SignedColor C)) {z : ℝ} (hz : z ∈ Icc 0 1) :
    ∃ U : CutContext (verticalTangle s).val z univ, U.colors = s := by
  let p (i : Fin s.length) : (verticalTangle s).val.surface.CorePoint := ⟨.inl i,z,hz⟩
  have loc (i) : (verticalTangle s).val.surface.location (p i) = ((i.val : ℝ) + 1,z) :=
    vertical_core s i z
  let U : CutContext (verticalTangle s).val z univ := {
    points := List.ofFn p
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨congrArg Prod.snd (loc i),trivial⟩
      · obtain ⟨i | j,t⟩ := q
        · rintro ⟨he,_⟩
          change ((verticalTangle s).val.surface.projectedCore (.inl i) t.val).2 = z at he
          rw [vertical_core s i t.val] at he
          refine ⟨i,?_⟩
          change (⟨Sum.inl i,⟨z,hz⟩⟩ : (verticalTangle s).val.surface.CorePoint) = _
          congr 1
          exact Subtype.ext he.symm
        · exact j.elim0
    ordered := List.pairwise_ofFn.mpr fun {i j} h ↦ by
      rw [loc,loc]
      exact add_lt_add_left (Nat.cast_lt.mpr h) _
    regular q _ := by rw [vertical_tangent]; exact one_ne_zero }
  refine ⟨U,?_⟩
  rw [CutContext.colors_eq_map]
  change (List.ofFn p).map _ = s
  rw [List.map_ofFn]
  refine Eq.trans ?_ (List.ofFn_getElem (xs := s))
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [vertical_tangent]
  change (if 0 < (if RibbonGraphs.strandStart s[i] = .bottom then (1:ℝ) else -1) * 1
    then SignedColor.up (RibbonGraphs.strandColor s[i]) else .down (RibbonGraphs.strandColor s[i])) = _
  cases s[i] <;> norm_num [RibbonGraphs.strandStart, RibbonGraphs.strandColor]

variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Place an elementary feature between two ordered families of vertical bands.
Every complete slicing of the resulting placement reads the padded feature
followed by the terminal identity. -/
theorem readWord_vertical_contexts (l r : List (SignedColor C))
    (P : LateralPlacement (verticalTangle l).val.surface G.surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val) (H := G)).surface
      (verticalTangle r).val.surface)
    (E : StandardProjection (P.coloredSurface (G := (verticalTangle l).val) (H := G)))
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) (F : LocalFeature G)
    (ctx : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = (F.event.lower D + F.event.upper D)/2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (single : ∀ e : Event G, e.Occurs → e = F.event)
    (w : RibbonWord s t) (read : F.read = ⟨s,t,w⟩) :
    d.readWord = ((((RibbonWord.id l).tensor w).tensor (.id r)).comp (.id _)) := by
  let S := HorizontalSlice.ofFeature D F ctx
  have cut {a b : List (SignedColor C)} {H : ColoredRibbonSurface C a b}
      {A : StandardProjection H} (f : LocalFeature H) (u : List (SignedColor C)) :=
    exists_vertical_cut u (Ioo_subset_Icc_self
      (f.event.height_interval_subset_interior f.occurs (f.event.center_mem_extent A)))
  obtain ⟨L,hL⟩ := cut (A := D) S.feature l
  obtain ⟨S₁,ev₁,read₁,left₁,right₁⟩ :=
    P.juxtaposition.exists_right_slice D E P.sameCoreHeights_right S L
  obtain ⟨R,hR⟩ := cut (A := E) S₁.feature r
  obtain ⟨S₂,ev₂,read₂,left₂,right₂⟩ :=
    Q.juxtaposition.exists_left_slice E K Q.sameCoreHeights_left S₁ R
  have unique (e : Event _) (he : e.Occurs) : e = S₂.feature.event := by
    rw [ev₂,ev₁]
    rcases Q.juxtaposition.occurs_cases Q.sameCoreHeights_left Q.sameCoreHeights_right he with
      ⟨e,rfl,h⟩ | ⟨e,rfl,h⟩
    · rcases P.juxtaposition.occurs_cases P.sameCoreHeights_left P.sameCoreHeights_right h with
        ⟨a,rfl,ha⟩ | ⟨a,rfl,ha⟩
      · exact (vertical_no_event l a ha).elim
      · exact congrArg (fun x ↦ Q.juxtaposition.leftEvent (P.juxtaposition.rightEvent x)) (single a ha)
    · exact (vertical_no_event r e h).elim
  have hl : S₂.leftContext.colors = l := by
    rw [left₂,left₁,hL]
    exact List.append_nil _
  have hr : S₂.rightContext.colors = r := by rw [right₂,right₁,hR]; rfl
  obtain ⟨n,en,wn⟩ := Slices.exists_step_read S₂ l r w hl hr (read₂.trans (read₁.trans read))
    (.vertical _)
  let e : K.SlicedProjection := {
    generic := d.generic
    slices := n
    complete a := by
      rw [en]
      change a ∈ [S₂.feature.event] ↔ _
      exact List.mem_singleton.trans ⟨fun h ↦ h ▸ S₂.feature.occurs,unique a⟩
    ordered := en ▸ List.pairwise_singleton _ _ }
  exact (d.readWord_eq e).trans wn

/-- Evaluation of a single feature between arbitrary vertical neighbors. -/
theorem SlicedProjection.realization_eq_evalInGeom_vertical_contexts
    (M : RibbonGraphCategoryData C) (l r : List (SignedColor C))
    (P : LateralPlacement (verticalTangle l).val.surface G.surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val) (H := G)).surface
      (verticalTangle r).val.surface)
    (E : StandardProjection (P.coloredSurface (G := (verticalTangle l).val) (H := G)))
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) (F : LocalFeature G)
    (ctx : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = (F.event.lower D + F.event.upper D)/2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (single : ∀ e : Event G, e.Occurs → e = F.event)
    (w : RibbonWord s t) (read : F.read = ⟨s,t,w⟩)
    (middle : letI := M.category; letI := M.monoidal
      cast (M.same _ _).symm G.isotopyClass = evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append w) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  rw [readWord_vertical_contexts l r P Q E d F ctx single w read]
  erw [evalInGeom_comp (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append,evalInGeom_id,Category.comp_id]
  have inner : cast (M.same _ _).symm (P.coloredSurface (G := (verticalTangle l).val)
      (H := G)).isotopyClass = evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append
        ((RibbonWord.id l).tensor w) := by
    apply eq_of_heq
    apply ((M.juxtaposition (verticalTangle l).val G).2 _ ⟨P.juxtaposition⟩).trans
    erw [M.vertical l,middle]
    exact (evalInGeom_tensor_heq (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append (.id l) w).symm
  apply eq_of_heq
  apply ((M.juxtaposition P.coloredSurface (verticalTangle r).val).2 _ ⟨Q.juxtaposition⟩).trans
  erw [inner,M.vertical r]
  exact (evalInGeom_tensor_heq (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append ((RibbonWord.id l).tensor w) (.id r)).symm

/-- A collared height change preserves a coupon-free elementary feature and
its evaluation with arbitrary vertical neighbors. -/
private theorem retimed_feature_contexts (M : RibbonGraphCategoryData C) (l r : List (SignedColor C))
    (I : HeightShift.Deformation) (hc : G.surface.coupons = 0)
    (P : LateralPlacement (verticalTangle l).val.surface (I.graph G).surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val) (H := I.graph G)).surface
      (verticalTangle r).val.surface)
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) (F : LocalFeature G)
    (ctx : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = (F.event.lower D + F.event.upper D)/2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (single : ∀ e : Event G, e.Occurs → e = F.event)
    (w : RibbonWord s t) (read : F.read = ⟨s,t,w⟩)
    (middle : letI := M.category; letI := M.monoidal
      cast (M.same _ _).symm G.isotopyClass = evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append w) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  let E := I.projection G D
  have empty (q : Fin G.surface.coupons) : False := (q.cast hc).elim0
  have centers : I.PreservesCouponCenters G D := fun q ↦ (empty q).elim
  let base := P.projection (verticalProjection l) E 0 0 (fun q ↦ q.elim0) (fun q ↦ (empty q).elim)
  apply d.realization_eq_evalInGeom_vertical_contexts (D := E) M l r P Q base (I.feature G F) _ _ w
    ((I.feature_read G F).trans read)
  · exact (congrArg (cast (M.same _ _).symm)
      (I.ambientIsotopic_mapColoredSurface G I.collared).isotopyClass_eq.symm).trans middle
  · intro p h
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    rw [I.feature_event, ← I.event_center G D centers, I.location] at h
    rw [I.feature_event,I.event_left,I.event_right,I.location]
    exact ctx p (I.strictMono.injective h)
  · intro e he
    obtain ⟨e,rfl⟩ := (I.events G).surjective e
    rw [I.feature_event]
    exact congrArg (I.events G) (single e ((I.event_occurs G e).mp he))

/-- Both signs of the retimed X and Z models reconstruct with arbitrary
vertical tangles on their left and right. -/
theorem SlicedProjection.realization_eq_evalInGeom_retimed_crossing_contexts
    (M : RibbonGraphCategoryData C) (l r : List (SignedColor C)) (V : C) (b : SignedColor C)
    (x : ℝ) (hx : x ≠ 0) (I : HeightShift.Deformation)
    (P : LateralPlacement (verticalTangle l).val.surface
      (I.graph (crossingTangle x hx (.down V) b).val).surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val)
      (H := I.graph (crossingTangle x hx (.down V) b).val)).surface (verticalTangle r).val.surface)
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  let a := SignedColor.down V
  let j := Crossing.signOfDepth x
  apply retimed_feature_contexts (D := Crossing.projection x hx a b) M l r I rfl P Q d
    (Crossing.feature x hx a b) (Crossing.feature_context x hx a b) (Crossing.event_eq_crossing x hx a b)
    _ (Crossing.feature_read x hx a b)
  have same := Crossing.isotopyClass_eq_of_signOfDepth_eq (hd := hx)
    (he := Crossing.signedDepth_ne_zero j) (Crossing.signOfDepth_signedDepth j).symm a b
  apply (congrArg (cast (M.same _ _).symm) same).trans
  change _ = evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append (crossing j (.down V) b)
  cases j <;> cases b <;> rfl

/-- The retimed quadratic positive cup reconstructs between arbitrary vertical tangles. -/
theorem SlicedProjection.realization_eq_evalInGeom_retimed_quadraticCup_contexts
    (M : RibbonGraphCategoryData C) (l r : List (SignedColor C)) (V : C) (I : HeightShift.Deformation)
    (P : LateralPlacement (verticalTangle l).val.surface
      (I.graph (QuadraticBend.coloredCup V).val).surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val)
      (H := I.graph (QuadraticBend.coloredCup V).val)).surface (verticalTangle r).val.surface)
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  apply retimed_feature_contexts (D := QuadraticBend.cupProjection V) M l r I rfl P Q d _
    (QuadraticBend.feature_context (QuadraticBend.cup_chart V) one_ne_zero (0 : Fin 1) rfl)
    (QuadraticBend.event_eq_extremum (QuadraticBend.cup_chart V) one_ne_zero (0 : Fin 1) rfl rfl rfl)
    _ (QuadraticBend.cup_feature_read V)
  exact congrArg (cast (M.same _ _).symm) (QuadraticBend.ambientIsotopic_cup V).isotopyClass_eq

/-- The retimed quadratic positive cap reconstructs between arbitrary vertical tangles. -/
theorem SlicedProjection.realization_eq_evalInGeom_retimed_quadraticCap_contexts
    (M : RibbonGraphCategoryData C) (l r : List (SignedColor C)) (V : C) (I : HeightShift.Deformation)
    (P : LateralPlacement (verticalTangle l).val.surface
      (I.graph (QuadraticBend.coloredCap V).val).surface)
    (Q : LateralPlacement (P.coloredSurface (G := (verticalTangle l).val)
      (H := I.graph (QuadraticBend.coloredCap V).val)).surface (verticalTangle r).val.surface)
    {K : StandardProjection (Q.coloredSurface (H := (verticalTangle r).val))}
    (d : K.SlicedProjection) :
    letI := M.category
    letI := M.monoidal
    cast (M.same _ _).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun s ↦ s) M.same M.append d.readWord := by
  let := M.category
  let := M.monoidal
  apply retimed_feature_contexts (D := QuadraticBend.capProjection V) M l r I rfl P Q d _
    (QuadraticBend.feature_context (QuadraticBend.cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl)
    (QuadraticBend.event_eq_extremum (QuadraticBend.cap_chart V) (neg_ne_zero.mpr one_ne_zero) (0 : Fin 1) rfl rfl rfl)
    _ (QuadraticBend.cap_feature_read V)
  exact congrArg (cast (M.same _ _).symm) (QuadraticBend.ambientIsotopic_cap V).isotopyClass_eq

end Turaev94.RibbonGraphs.StandardProjection
