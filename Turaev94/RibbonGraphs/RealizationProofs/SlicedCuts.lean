/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedFeature

/-!
# Horizontal fibers in a lateral placement

Pull a horizontal range back by the translation on each side. The complete cut
on the union lists the left fiber first and the right fiber second, as follows
from the separating sheet at that height. Its color list is the concatenation
of the two given color lists.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection RibbonSurface

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {K : ColoredRibbonSurface C (s++u) (t++v)}

namespace StandardProjection.CutContext

/-- A cut's color list can be computed directly on its ordinary points. -/
theorem colors_eq_map {z : ℝ} {A : Set ℝ} (L : CutContext G z A) : L.colors =
    L.points.map (fun p ↦ if 0 < G.surface.direction p.1 * (G.surface.tangent p).2 then
      SignedColor.up (StandardProjection.strandColor G p.1) else .down (StandardProjection.strandColor G p.1)) := by
  unfold CutContext.colors regularColor
  rw [← List.attach_map_subtype_val L.points] at ⊢
  simp

end StandardProjection.CutContext

namespace Juxtaposition

variable (T : Juxtaposition G H K) (z : ℝ) (A : Set ℝ)

theorem left_before_right (x : G.surface.CorePoint) (y : H.surface.CorePoint)
    (h : (G.surface.location x).2 = (H.surface.location y).2) :
    (K.surface.location (T.leftPoint x)).1 < (K.surface.location (T.rightPoint y)).1 := by
  have hl := T.placement.left_side _ (G.surface.coreCurve_mem_support x)
  have hr := T.placement.right_side _ (H.surface.coreCurve_mem_support y)
  change _ < boundaryOffset _ _ (G.surface.location x).2 + _ at hl
  change boundaryOffset _ _ (H.surface.location y).2 + _ < _ at hr
  rw [h] at hl
  erw [T.left.location x,T.right.location y]
  exact hl.trans hr

variable (L : CutContext G z ((fun x ↦ x+T.placement.leftShift z) ⁻¹' A))
    (R : CutContext H z ((fun x ↦ x+T.placement.rightShift z) ⁻¹' A))

/-- The complete ordered cut of the juxtaposed surface in an arbitrary horizontal range. -/
def cut : CutContext K z A where
  points := L.points.map T.leftPoint ++ R.points.map T.rightPoint
  complete p := by
    simp only [List.mem_append,List.mem_map]
    constructor
    · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
      · obtain ⟨hz,ha⟩ := (L.complete _).mp hx
        erw [T.left.location x]
        exact ⟨hz,by change _+_ ∈ A; rw [hz]; exact ha⟩
      · obtain ⟨hz,ha⟩ := (R.complete _).mp hx
        erw [T.right.location x]
        exact ⟨hz,by change _+_ ∈ A; rw [hz]; exact ha⟩
    · rintro ⟨hz,ha⟩
      rcases T.point_cases p with ⟨x,rfl⟩|⟨x,rfl⟩
      · erw [T.left.location x] at hz ha
        exact .inl ⟨x,(L.complete x).mpr ⟨hz,by change _ + _ ∈ A; rwa [← hz]⟩,rfl⟩
      · erw [T.right.location x] at hz ha
        exact .inr ⟨x,(R.complete x).mpr ⟨hz,by change _ + _ ∈ A; rwa [← hz]⟩,rfl⟩
  ordered := by
    rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨L.ordered.imp_of_mem ?_,R.ordered.imp_of_mem ?_,?_⟩
    · intro x y hx hy h
      erw [T.left.location x,T.left.location y]
      simpa only [((L.complete _).mp hx).1,((L.complete _).mp hy).1,add_lt_add_iff_right]
    · intro x y hx hy h
      erw [T.right.location x,T.right.location y]
      simpa only [((R.complete _).mp hx).1,((R.complete _).mp hy).1,add_lt_add_iff_right]
    · intro x hx y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
      exact T.left_before_right _ _ (((L.complete _).mp hp).1.trans ((R.complete _).mp hq).1.symm)
  regular p hp := by
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      erw [T.left.tangent T.placement.left_smooth x]
      exact L.regular x hx
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      erw [T.right.tangent T.placement.right_smooth x]
      exact R.regular x hx

theorem cut_colors : (T.cut z A L R).colors = L.colors ++ R.colors := by
  simp only [CutContext.colors_eq_map,cut,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_apply,leftPoint]
    rw [T.left.direction_eq,T.left.strandColor_eq,T.left.tangent T.placement.left_smooth]
  · apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_apply,rightPoint]
    rw [T.right.direction_eq,T.right.strandColor_eq,T.right.tangent T.placement.right_smooth]

end Juxtaposition

end

end Turaev94.RibbonGraphs
