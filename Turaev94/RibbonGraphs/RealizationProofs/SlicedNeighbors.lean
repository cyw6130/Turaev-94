/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedRanges

/-!
# The ordinary neighbors of a feature in a lateral union

An event of the left input retains its left neighbors and acquires the whole
right fiber after its right neighbors. The dual formula for an event of the
right input puts the whole left fiber before its left neighbors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection RibbonSurface

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {K : ColoredRibbonSurface C (s++u) (t++v)}

namespace StandardProjection.CutContext

def changeRange {z A} (L : CutContext G z A) (B : Set ℝ)
    (h : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      ((G.surface.location p).1 ∈ A ↔ (G.surface.location p).1 ∈ B)) : CutContext G z B where
  points := L.points
  complete p := (L.complete p).trans (and_congr_right (h p))
  ordered := L.ordered
  regular := L.regular

def emptyOfDisjoint {z A} (h : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z → (G.surface.location p).1 ∉ A) :
    CutContext G z A where
  points := []
  complete p := ⟨fun hp ↦ (List.not_mem_nil hp).elim,fun hp ↦ (h p hp.1 hp.2).elim⟩
  ordered := .nil
  regular _ hp := (List.not_mem_nil hp).elim

end StandardProjection.CutContext

namespace Juxtaposition

variable (T : Juxtaposition G H K) (D : StandardProjection G) (E : StandardProjection H) (P : StandardProjection K)

private theorem left_bounds (e : Event G) (p : H.surface.CorePoint) (hp : (H.surface.location p).2 = e.center D) :
    e.left D + T.placement.leftShift (e.center D) < (H.surface.location p).1 + T.placement.rightShift (e.center D) ∧
    e.right D + T.placement.leftShift (e.center D) < (H.surface.location p).1 + T.placement.rightShift (e.center D) := by
  obtain ⟨x,hx,y,hy,h,k⟩ := e.exists_edge_points D
  have bound (a : Space) (ha : a ∈ G.surface.support) {w : ℝ} (hw : picture a = (w,e.center D)) := by
    have l := T.placement.left_side a ha
    have r := T.placement.right_side _ (H.surface.coreCurve_mem_support p)
    change a.1+T.placement.leftShift a.2.2 < boundaryOffset _ _ a.2.2 + _ at l
    change boundaryOffset _ _ (H.surface.location p).2 + _ < (H.surface.location p).1 + T.placement.rightShift (H.surface.location p).2 at r
    rw [show a.1 = w from congrArg Prod.fst hw, show a.2.2 = e.center D from congrArg Prod.snd hw] at l
    rw [hp] at r
    exact l.trans r
  exact ⟨bound x hx h,bound y hy k⟩

private theorem right_bounds (e : Event H) (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = e.center E) :
    (G.surface.location p).1 + T.placement.leftShift (e.center E) < e.left E + T.placement.rightShift (e.center E) ∧
    (G.surface.location p).1 + T.placement.leftShift (e.center E) < e.right E + T.placement.rightShift (e.center E) := by
  obtain ⟨x,hx,y,hy,h,k⟩ := e.exists_edge_points E
  have bound (a : Space) (ha : a ∈ H.surface.support) {w : ℝ} (hw : picture a = (w,e.center E)) := by
    have l := T.placement.left_side _ (G.surface.coreCurve_mem_support p)
    have r := T.placement.right_side a ha
    change boundaryOffset _ _ a.2.2 + _ < a.1+T.placement.rightShift a.2.2 at r
    change (G.surface.location p).1 + T.placement.leftShift (G.surface.location p).2 < boundaryOffset _ _ (G.surface.location p).2 + _ at l
    rw [show a.1 = w from congrArg Prod.fst hw, show a.2.2 = e.center E from congrArg Prod.snd hw] at r
    rw [hp] at l
    exact l.trans r
  exact ⟨bound x hx h,bound y hy k⟩

/-- An actual transported horizontal slice, with the whole right fiber appended. -/
theorem exists_left_slice (hh : SameCoreHeights (T.bands ∘ Sum.inl) (T.annuli ∘ Sum.inl))
    (S : HorizontalSlice D) (U : CutContext H (S.feature.event.center D) univ) :
    ∃ M : HorizontalSlice P, M.feature.event = T.leftEvent S.feature.event ∧ M.feature.read = S.feature.read ∧
      M.leftContext.colors = S.leftContext.colors ∧ M.rightContext.colors = S.rightContext.colors ++ U.colors := by
  let e := S.feature.event
  let z := e.center D
  let a := T.placement.leftShift z
  let b := T.placement.rightShift z
  let F := T.left.mapFeature T.placement.left_smooth hh S.feature
  have ev : F.event = T.leftEvent e := T.left.mapFeature_event T.placement.left_smooth hh S.feature
  have cz : F.event.center P = z := ev ▸ T.left.event_center D P e
  have edges := T.left.event_edges D P e
  have lE : F.event.left P = e.left D + a := ev ▸ edges.1
  have rE : F.event.right P = e.right D + a := ev ▸ edges.2
  let LL := S.leftContext.changeRange ((fun x : ℝ ↦ x+a) ⁻¹' Iio (F.event.left P)) fun p _ ↦ by
    change _ < _ ↔ _+_ < _; rw [lE,add_lt_add_iff_right]
  let LR := S.rightContext.changeRange ((fun x : ℝ ↦ x+a) ⁻¹' Ioi (F.event.right P)) fun p _ ↦ by
    change _ < _ ↔ _ < _+_; rw [rE,add_lt_add_iff_right]
  let RL : CutContext H z ((fun x : ℝ ↦ x+b) ⁻¹' Iio (F.event.left P)) := .emptyOfDisjoint fun p hp ↦ by
    change ¬ _+b < _; rw [lE]; exact (T.left_bounds D e p hp).1.asymm
  let RR := U.changeRange ((fun x : ℝ ↦ x+b) ⁻¹' Ioi (F.event.right P)) fun p hp ↦ by
    exact iff_of_true trivial (rE ▸ (T.left_bounds D e p hp).2)
  let L := T.cut z _ LL RL
  let R := T.cut z _ LR RR
  let M : HorizontalSlice P := ⟨F,HeightShift.Deformation.castCut cz.symm rfl L,HeightShift.Deformation.castCut cz.symm rfl R⟩
  refine ⟨M,ev,T.left.mapFeature_read T.placement.left_smooth hh S.feature,?_,?_⟩
  · exact (HeightShift.Deformation.castCut_colors cz.symm rfl L).trans ((T.cut_colors z _ LL RL).trans (List.append_nil _))
  · exact (HeightShift.Deformation.castCut_colors cz.symm rfl R).trans (T.cut_colors z _ LR RR)

/-- An actual transported horizontal slice, with the whole left fiber prepended. -/
theorem exists_right_slice (hh : SameCoreHeights (T.bands ∘ Sum.inr) (T.annuli ∘ Sum.inr))
    (S : HorizontalSlice E) (U : CutContext G (S.feature.event.center E) univ) :
    ∃ M : HorizontalSlice P, M.feature.event = T.rightEvent S.feature.event ∧ M.feature.read = S.feature.read ∧
      M.leftContext.colors = U.colors ++ S.leftContext.colors ∧ M.rightContext.colors = S.rightContext.colors := by
  let e := S.feature.event
  let z := e.center E
  let a := T.placement.leftShift z
  let b := T.placement.rightShift z
  let F := T.right.mapFeature T.placement.right_smooth hh S.feature
  have ev : F.event = T.rightEvent e := T.right.mapFeature_event T.placement.right_smooth hh S.feature
  have cz : F.event.center P = z := ev ▸ T.right.event_center E P e
  have edges := T.right.event_edges E P e
  have lE : F.event.left P = e.left E + b := ev ▸ edges.1
  have rE : F.event.right P = e.right E + b := ev ▸ edges.2
  let LL := U.changeRange ((fun x : ℝ ↦ x+a) ⁻¹' Iio (F.event.left P)) fun p hp ↦ by
    exact iff_of_true trivial (lE ▸ (T.right_bounds E e p hp).1)
  let LR : CutContext G z ((fun x : ℝ ↦ x+a) ⁻¹' Ioi (F.event.right P)) := .emptyOfDisjoint fun p hp ↦ by
    change ¬ _ < _+a; rw [rE]; exact (T.right_bounds E e p hp).2.asymm
  let RL := S.leftContext.changeRange ((fun x : ℝ ↦ x+b) ⁻¹' Iio (F.event.left P)) fun p _ ↦ by
    change _ < _ ↔ _+_ < _; rw [lE,add_lt_add_iff_right]
  let RR := S.rightContext.changeRange ((fun x : ℝ ↦ x+b) ⁻¹' Ioi (F.event.right P)) fun p _ ↦ by
    change _ < _ ↔ _ < _+_; rw [rE,add_lt_add_iff_right]
  let L := T.cut z _ LL RL
  let R := T.cut z _ LR RR
  let M : HorizontalSlice P := ⟨F,HeightShift.Deformation.castCut cz.symm rfl L,HeightShift.Deformation.castCut cz.symm rfl R⟩
  refine ⟨M,ev,T.right.mapFeature_read T.placement.right_smooth hh S.feature,?_,?_⟩
  · exact (HeightShift.Deformation.castCut_colors cz.symm rfl L).trans (T.cut_colors z _ LL RL)
  · exact (HeightShift.Deformation.castCut_colors cz.symm rfl R).trans (T.cut_colors z _ LR RR)

end Juxtaposition

end

end Turaev94.RibbonGraphs
