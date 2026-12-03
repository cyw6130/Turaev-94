/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.PieceReparametrization
import Turaev94.RibbonGraphs.CategoryLaws.SeamTransport
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Turaev94.RibbonGraphs.CategoryLaws.RibbonFamilies

/-!
# Transporting oriented bands through the flat collar

At the joining plane the flat motion has identity differential and the
matching fixes each free slot. In the open half of the slab the chain
rule transports the positive transverse vectors through the two collars.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)} {G H : ColoredRibbonSurface C r s} {I : AmbientIsotopy}

theorem AmbientIsotopy.symm_flatAt (I : AmbientIsotopy) (e : Base) {d : ℝ} (hd : 0 < d) (d1 : d < 1) :
    (I.flatAt e hd d1).symm = I.symm.flatAt e hd d1 := by cases e <;> rfl

private theorem maps_band (m : ColoredMatching I G H) (e : Base) {d a b : ℝ}
    (hd : 0 < d) (d1 : d < 1) (ca : G.surface.HasPieceCollar e a) (cb : H.surface.HasPieceCollar e b)
    (da : d < a) (db : d < b) (i : Fin G.surface.bands) :
    MapsTo (I.flatAt e hd d1).tangentEndpoint (G.surface.band i).orientedSupport (H.surface.band (m.bands i)).orientedSupport := by
  rintro ⟨p,v⟩ h
  have hs := G.surface.in_slab _ (G.surface.band_subset i ((G.surface.band i).fst_mem_of_mem_orientedSupport h))
  have nonneg := ((e.inwardHeight_mem _).mpr hs).1
  obtain plane|pos := nonneg.eq_or_lt
  · rw [I.flatAt_tangent_plane e hd d1 p v plane.symm]
    have slot := ((ca p hs (by linarith)).1 i v).mp h
    apply ((cb p hs (by linarith)).1 (m.bands i) v).mpr
    obtain ⟨⟨j,hj,where_⟩,sign⟩ := slot
    exact ⟨⟨j,(congrArg Prod.fst (m.freeEnd_eq e j)).symm.trans (congrArg m.bands hj),where_⟩,sign⟩
  · let D := e.mapInward (collarDown d)
    let z := mapPointTangent D (p,v)
    have each := ca.band_tangent da (isCollarCoordinate_down hd d1.le) i p v h pos
    have target : I.tangentEndpoint z ∈ (H.surface.band (m.bands i)).orientedSupport := by
      rw [← m.band_surface]; exact mem_image_of_mem _ each
    have ds : D p ∈ slab := e.mapInward_slab (isCollarCoordinate_down hd d1.le).slab hs
    have dp : 0 < e.inwardHeight (D p).2.2 := (e.mapInward_height ..) ▸ collarDown_pos hd pos
    rw [I.flatAt_tangent_inward e hd d1 p v hs pos]
    exact cb.band_tangent db (isCollarCoordinate_up hd d1.le) _ _ _ target (I.inward_pos e ds dp)

/-- The conjugated motion carries each oriented band onto its original matching partner. -/
theorem ColoredMatching.flatAt_band_surface (m : ColoredMatching I G H) (e : Base) {d a b : ℝ}
    (hd : 0 < d) (d1 : d < 1) (ca : G.surface.HasPieceCollar e a) (cb : H.surface.HasPieceCollar e b)
    (da : d < a) (db : d < b) (i : Fin G.surface.bands) :
    (I.flatAt e hd d1).tangentEndpoint '' (G.surface.band i).orientedSupport =
      (H.surface.band (m.bands i)).orientedSupport := by
  apply (maps_band m e hd d1 ca cb da db i).image_subset.antisymm
  intro x hx
  have hs := H.surface.in_slab _ (H.surface.band_subset _ ((H.surface.band _).fst_mem_of_mem_orientedSupport hx))
  refine ⟨(I.flatAt e hd d1).symm.tangentEndpoint x,?_,(I.flatAt e hd d1).symm.leftInvOn_tangentEndpoint hs⟩
  have h := maps_band m.symm e hd d1 cb ca db da (m.bands i) hx
  simpa only [I.symm_flatAt,ColoredMatching.symm,Equiv.symm_apply_apply] using h

end Turaev94.RibbonGraphs

