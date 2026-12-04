/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalModels
public import Turaev94.KirbyCalculus.MovesProofs.SlideBand
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import all Turaev94.KirbyCalculus.MovesProofs.SpaceImage
import all Turaev94.KirbyCalculus.InvarianceProofs.AnnularOrientation
import all Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsCharts
import Turaev94.RibbonGraphs.ProjectionProofs.FlatCoupons

/-!
# A relative flat window for the attaching band

Inside the common placement of a handle-slide, both marked attaching arcs
can be made horizontal sides of one arbitrarily small Euclidean rectangle.
The ambient deformation is supported in an open chart of the band disjoint
from the fixed graph, the spectator ribbons and the stationary core.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.HandleSlide

open CategoryTheory RibbonGraphs Set Filter Function
open scoped Topology ContDiff

private theorem exists_rectangle_chart (P : Rectangle) {U : Set Space}
    (ho : IsOpen U) (hu : P.support ⊆ U) :
    ∃ e : OpenPartialHomeomorph Space Space,
      ({0} ×ˢ unitSquare) ⊆ e.source ∧ e.target ⊆ U ∧
      (e : Space → Space) = P.normalCoordinates ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  let F := P.normalCoordinates
  let K := ({0} : Set ℝ) ×ˢ unitSquare
  let W := {x | (fderiv ℝ F x).IsInvertible}
  have smooth := P.contDiff_normalCoordinates
  have openW : IsOpen W := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (smooth.continuous_fderiv (by simp))
  have good : K ⊆ W := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    obtain rfl : t = 0 := ht
    exact P.invertible_normalCoordinates hp _ (Annulus.volume_chartNormal_pos _ (P.immersion p hp))
  have inj : InjOn F K := by
    rintro ⟨u,p⟩ ⟨hu,hp⟩ ⟨w,r⟩ ⟨hw,hr⟩ eq
    obtain rfl : u = 0 := hu
    obtain rfl : w = 0 := hw
    exact Prod.ext rfl (P.embedding hp hr ((P.normalCoordinates_zero p).symm.trans
      (eq.trans (P.normalCoordinates_zero r))))
  have regular {x : Space} (hx : x ∈ W) : ∃ E : Space ≃L[ℝ] Space,
      HasStrictFDerivAt F (E : Space →L[ℝ] Space) x := by
    obtain ⟨E,he⟩ := hx
    exact ⟨E, he.symm ▸ smooth.hasStrictFDerivAt (by decide)⟩
  obtain ⟨V, hV, hKV, hi⟩ := inj.exists_isOpen_superset
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc))
    (fun _ _ ↦ smooth.continuous.continuousAt) (fun x hx ↦ by
      obtain ⟨_, d⟩ := regular (good hx)
      exact ⟨_, (d.toOpenPartialHomeomorph F).open_source.mem_nhds
        d.mem_toOpenPartialHomeomorph_source, (d.toOpenPartialHomeomorph F).injOn⟩)
  let B := V ∩ W ∩ F ⁻¹' U
  have openB : IsOpen B := (hV.inter openW).inter (ho.preimage smooth.continuous)
  have hKB : K ⊆ B := by
    rintro ⟨t,p⟩ h
    refine ⟨⟨hKV h, good h⟩, hu ?_⟩
    obtain rfl : t = 0 := h.1
    exact ⟨p,h.2,(P.normalCoordinates_zero p).symm⟩
  have openMap : IsOpenMap (B.domRestrict F) := by
    apply IsOpenMap.of_nhds_le
    intro x
    obtain ⟨_, d⟩ := regular x.property.1.2
    change 𝓝 (F x.val) ≤ map (F ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr (openB.mem_nhds x.property),
      d.map_nhds_eq_of_equiv]
  let b := (hi.mono (show B ⊆ V from fun _ h ↦ h.1.1)).toPartialEquiv F B
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict b smooth.continuous.continuousOn openMap openB
  refine ⟨e, hKB, ?_, rfl, ?_⟩
  · rintro y ⟨x,hx,rfl⟩
    exact hx.2
  · intro y hy
    obtain ⟨_, d⟩ := regular (x := e.symm y) (e.map_target hy).1.2
    exact (e.contDiffAt_symm hy d.hasFDerivAt smooth.contDiffAt).contDiffWithinAt

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} {h : HandleSlide P Q}

/-- In a common framed position the physical attaching rectangle admits a flat
window of arbitrarily small radius. Both marked attaching arcs retain their
specified parameters. The ambient motion fixes the old graph, every placed
spectator ribbon and the placed stationary core at all times in the slab. -/
theorem FramedPosition.exists_flat_attachingBand (S : h.FramedPosition) (ε : ℝ) (pos : 0 < ε) :
    ∃ (B : Rectangle) (U : Set Space) (J : AmbientIsotopy) (w d : ℝ),
      let f (x : Space) := S.placement.forward (1,x)
      let c := f (B.param (1/2,1/2))
      IsOpen U ∧ f '' B.support ⊆ U ∧ U ⊆ f '' S.region ∧
      Disjoint U (f '' range (P.link.curve h.stationary)) ∧
      (∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, x ∉ U → J.forward (t,x) = x) ∧
      (∀ u, B.param (u,0) = P.link.curve h.moving (u-1/2)) ∧
      (∀ u, B.param (u,1) = h.parallel.curve 1
        (if h.sameDirection then Real.pi-(u-1/2) else -(Real.pi-(u-1/2)))) ∧
      B.support ∩ h.annulus.support = B.base .top ∧
      0 < w ∧ 0 < d ∧ (∀ u ∈ unitSquare, J.endpoint (f (B.param u)) =
        (c.1+w*(u.1-1/2),c.2.1,c.2.2+d*(u.2-1/2))) ∧
      (J.endpoint ∘ f) '' B.support ⊆ Metric.ball c ε := by
  obtain ⟨B,inside,bottom,top,_,edge,away,_⟩ := h.exists_attachingBand
  let f := S.placement.endMap
  let inv := S.placement.invMap
  let M : Coupon := ⟨S.placement.mapRectangle B⟩
  let V := range (P.link.curve h.stationary)
  let W := inv ⁻¹' (S.region ∩ Vᶜ) ∩ {x : Space | x.2.2 ∈ Ioo (0 : ℝ) 1}
  have left (x) : inv (f x) = x := S.placement.invert x
  have param (u) : M.param u = f (B.param u) := rfl
  have op : IsOpen W :=
    ((S.isOpen_region.inter (P.link.isCompact_range_curve _).isClosed.isOpen_compl).preimage
      (S.placement.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).continuous).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have sub : M.support ⊆ W := by
    rintro _ ⟨u,hu,rfl⟩
    have hb : B.param u ∈ B.support := ⟨u,hu,rfl⟩
    have hs : B.param u ∈ h.support := Or.inl (inside hb)
    change inv (M.param u) ∈ S.region ∩ Vᶜ ∧ _
    rw [param,left]
    exact ⟨⟨S.support_subset hs,disjoint_left.mp (away _ h.different.symm) hb⟩,
      S.in_slab _ (.inl (.inl hs))⟩
  obtain ⟨e,src,tgt,eq,smoothInv⟩ := exists_rectangle_chart M.toRectangle op sub
  have chart (u : ℝ × ℝ) : e (0,u) = M.param u :=
    (congrFun eq _).trans (M.normalCoordinates_zero u)
  have cover : f '' B.support ⊆ e.target := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [show f (B.param u) = e (0,u) from (chart u).symm]
    exact e.map_source (src ⟨rfl,hu⟩)
  let c := f (B.param (1/2,1/2))
  have ctr : c ∈ e.target := cover ⟨_,⟨(1/2,1/2),by norm_num [unitSquare],rfl⟩,rfl⟩
  obtain ⟨J,w,d,hw,hd,flat,small,fix⟩ := M.exists_flattening_isotopy e src
    (eq.symm ▸ M.contDiff_normalCoordinates) smoothInv (fun x hx ↦ (tgt hx).2) chart 0
    (fun t _ ↦ by simpa only [smul_zero,add_zero,param] using ctr)
    (W := Metric.ball c ε) (by simpa only [add_zero,param] using Metric.ball_mem_nhds c pos)
  refine ⟨B,e.target,J,w,d,e.open_target,cover,?_,?_,fun _ hx ↦ (tgt hx).2,fix,
    bottom,top,edge,hw,hd,?_,?_⟩
  · intro x hx
    exact ⟨inv x,(tgt hx).1.1,S.placement.right_inv 1 ⟨zero_le_one,le_rfl⟩ x⟩
  · apply disjoint_left.mpr
    rintro _ hx ⟨y,hy,rfl⟩
    have outside : inv (f y) ∉ V := (tgt hx).1.2
    exact outside ((left y).symm ▸ hy)
  · intro u hu
    change J.endpoint (f (B.param u)) = (c.1+w*(u.1-1/2),c.2.1,c.2.2+d*(u.2-1/2))
    simpa only [add_zero,param,c] using flat u hu
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact small ⟨_,⟨u,hu,rfl⟩,rfl⟩

end Turaev94.KirbyCalculus.HandleSlide
