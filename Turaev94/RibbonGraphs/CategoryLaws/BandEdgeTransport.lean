/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.DirectedCollars
public import Turaev94.RibbonGraphs.CategoryLaws.MatchingSupport
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Transport of the lateral edges of a matched rectangular band

A point on the open lateral arc belongs neither to a base nor to the
parameter interior. These properties survive an ambient diffeomorphism.
Closure adds the two corners, and connectedness selects a single
target edge once one common point is specified.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory MonoidalCategory
open scoped Topology

private noncomputable def movedRectangle (I : AmbientIsotopy) (P : Rectangle) (sl : P.support ⊆ slab) : Rectangle where
  param := I.endpoint ∘ P.param
  smooth := (I.smooth.comp (contDiff_const.prodMk contDiff_id)).comp P.smooth
  embedding := fun _ hq _ hr eq ↦ P.embedding hq hr (I.leftInvOn_endpoint.injOn (sl (mem_image_of_mem _ hq))
    (sl (mem_image_of_mem _ hr)) eq)
  immersion := by
    intro q hq u v eq
    rw [fderiv_comp q (I.differentiable_endpoint _) (P.smooth.differentiable (by decide) _)] at eq
    have hs := sl (mem_image_of_mem P.param hq)
    have du := I.leftInvOn_tangentEndpoint.injOn (x₁ := (P.param q,fderiv ℝ P.param q u))
      (x₂ := (P.param q,fderiv ℝ P.param q v)) hs hs (Prod.ext rfl eq)
    exact P.immersion q hq (congrArg Prod.snd du)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)} {G H : ColoredRibbonSurface C r s} {I : AmbientIsotopy}

/-- Once the image of one point lies on the designated target edge, the entire edge maps there. -/
theorem ColoredMatching.mapsTo_directedSide_of_contact (m : ColoredMatching I G H) (i : Fin G.surface.bands)
    (contact : (I.endpoint '' (G.surface.band i).directedSide ∩
      (H.surface.band (m.bands i)).directedSide).Nonempty) :
    MapsTo I.endpoint (G.surface.band i).directedSide (H.surface.band (m.bands i)).directedSide := by
  let P := G.surface.band i
  let Q := H.surface.band (m.bands i)
  let c : ℝ := if P.start = .bottom then 1 else 0
  have cw : c ∈ Icc 0 1 := by dsimp [c]; split_ifs <;> norm_num
  let path (z : ℝ) := I.endpoint (P.param (c,z))
  have cp : Continuous path := I.differentiable_endpoint.continuous.comp (P.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have sl : P.support ⊆ slab := fun _ hp ↦ G.surface.in_slab _ (G.surface.band_subset i hp)
  let R := movedRectangle I P.toRectangle sl
  obtain ⟨_,_,ga,_,_,_⟩ := G.surface.orientation
  obtain ⟨_,_,hb,_,_,_⟩ := H.surface.orientation
  have eq : R.support = Q.support := (image_comp I.endpoint P.param unitSquare).trans (I.image_support_of_oriented (ga i) (hb _) (m.band_surface i))
  obtain ⟨base,_,matchBase⟩ := m.band_bases i
  have step (z : ℝ) (hz : z ∈ Ioo 0 1) : path z ∈ Q.directedSide ∪ Q.oppositeSide := by
    have hq : (c,z) ∈ unitSquare := ⟨cw,⟨hz.1.le,hz.2.le⟩⟩
    have member : path z ∈ Q.support := eq ▸ mem_image_of_mem R.param hq
    obtain ⟨q,qs,he⟩ := member
    have inner := R.interior_iff_of_support_germ Q.toRectangle hq qs he.symm
      (Filter.Eventually.of_forall (fun x ↦ Iff.of_eq (congrArg (x ∈ ·) eq)))
    have noBase (e : Base) (h : q.2 = e.coordinate) : False := by
      have hits : path z ∈ Q.base e := ⟨q.1,qs.1,(congrArg Q.param (show (q.1,e.coordinate) = q from Prod.ext rfl h.symm)).trans he⟩
      rw [← base.apply_symm_apply e] at hits
      obtain ⟨w,hw,ee⟩ := (matchBase (base.symm e)).symm ▸ hits
      have same := I.leftInvOn_endpoint.injOn (sl ((P.base_subset_support _ hw))) (sl (mem_image_of_mem P.param hq)) ee
      obtain ⟨u,hu,ue⟩ := hw
      have ht : (base.symm e).coordinate ∈ Icc 0 1 := by cases base.symm e <;> norm_num [Base.coordinate]
      have bad := congrArg Prod.snd (P.embedding (show (u,_) ∈ unitSquare from ⟨hu,ht⟩) hq (ue.trans same))
      cases h' : base.symm e with
      | bottom => rw [h'] at bad; exact hz.1.ne bad
      | top => rw [h'] at bad; exact hz.2.ne bad.symm
    have qz : q.2 ∈ Ioo 0 1 := ⟨lt_of_le_of_ne qs.2.1 (fun h ↦ noBase .bottom h.symm),
      lt_of_le_of_ne qs.2.2 (noBase .top)⟩
    apply (Q.mem_side_union_iff _).mpr
    refine ⟨q,qs,he,?_⟩
    by_contra! notEnd
    have hqi : q ∈ interior unitSquare := by
      rw [unitSquare,interior_prod_eq,interior_Icc,mem_prod]
      exact ⟨⟨lt_of_le_of_ne qs.1.1 notEnd.1.symm,lt_of_le_of_ne qs.1.2 notEnd.2⟩,qz⟩
    have ci := inner.mpr hqi
    rw [unitSquare,interior_prod_eq,interior_Icc,mem_prod] at ci
    have wrong := ci.1
    dsimp [c] at wrong
    split_ifs at wrong <;> simp at wrong
  have cl (x : ℝ) : IsClosed ((fun z : ℝ ↦ Q.param (x,z)) '' Icc 0 1) :=
    (isCompact_Icc.image (Q.smooth.continuous.comp (continuous_const.prodMk continuous_id))).isClosed
  have closed : IsClosed (path ⁻¹' (Q.directedSide ∪ Q.oppositeSide)) := ((cl _).union (cl _)).preimage cp
  have included : Ioo (0:ℝ) 1 ⊆ path ⁻¹' (Q.directedSide ∪ Q.oppositeSide) := fun _ hz ↦ step _ hz
  have all := closure_minimal included closed
  rw [closure_Ioo zero_ne_one] at all
  have imageEq : path '' Icc 0 1 = I.endpoint '' P.directedSide := image_comp I.endpoint (fun z ↦ P.param (c,z)) _
  have conn := (isConnected_Icc (a := (0:ℝ)) zero_le_one).image path cp.continuousOn
  obtain yes|no := isPreconnected_iff_subset_of_disjoint_closed.mp conn.isPreconnected Q.directedSide Q.oppositeSide
    (cl _) (cl _) (image_subset_iff.mpr all) (by rw [Q.disjoint_sides.inter_eq,inter_empty])
  · exact image_subset_iff.mp (imageEq ▸ yes)
  · obtain ⟨x,moved,marked⟩ := contact
    exact (disjoint_left.mp Q.disjoint_sides marked (no (imageEq.symm ▸ moved))).elim

end Turaev94.RibbonGraphs

