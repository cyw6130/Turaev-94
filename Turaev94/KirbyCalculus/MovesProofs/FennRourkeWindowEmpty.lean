/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.Stabilization
public import Turaev94.KirbyCalculus.FennRourke
import all Turaev94.KirbyCalculus.MovesProofs.MeridianDisk
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeSeparated
import all Turaev94.KirbyCalculus.InvarianceProofs.SeparatedDiskPosition
import Turaev94.KirbyCalculus.InvarianceProofs.CoreAlignment
import Turaev94.KirbyCalculus.MovesProofs.LabeledMotion
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The unnormalized Fenn–Rourke sum in an empty spatial window

A small round circle can enter the empty cylinder through any picture disk
disjoint from the projected pair. Lift it to the central depth, then expand
and tilt it inside the cylinder. Only a single free picture point is needed
for this construction. The projected meridian itself may cross the exterior.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Real Set Metric TauCeti
open ColoredSurgeryProjection
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)}

private def TwistCylinder.pictureInterior (U : TwistCylinder) : Set ℂ :=
  {z | |z.re-U.center.re| < U.radius ∧ z.im ∈ Ioo U.bottom U.top}

private theorem TwistCylinder.isOpen_pictureInterior (U : TwistCylinder) : IsOpen U.pictureInterior :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private def picture (p : Space) : ℂ := ⟨p.1,p.2.2⟩

private theorem continuous_picture : Continuous picture :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk continuous_snd.snd)

private theorem TwistCylinder.at_depth_mem (U : TwistCylinder) {z : ℂ} (hz : z ∈ U.pictureInterior) :
    (z.re,U.center.im,z.im) ∈ U.window := by
  refine ⟨?_,Ioo_subset_Icc_self hz.2⟩
  have shift : U.displacement (z.re,U.center.im,z.im) = ((z.re-U.center.re : ℝ) : ℂ) :=
    Complex.ext rfl (sub_self _)
  rw [shift,Complex.norm_real,Real.norm_eq_abs]
  linarith [hz.1,U.radius_pos]

private theorem exists_picture_disk (U : TwistCylinder)
    (gap : (U.pictureInterior \ (picture '' P.graph.surface.support)).Nonempty) :
    ∃ disk : P.SeparatedDisk, closedBall disk.center disk.radius ⊆ U.pictureInterior := by
  let S := range P.link.lifted ∪ P.graph.surface.support
  have closed := (SurgeryPair.SeparatedDisk.compact_pair P).image continuous_picture
  have dense : Dense (⋂ i : Fin m, (range (P.link.plane i))ᶜ) := by
    apply dense_iInter_of_isOpen
    · intro i
      have eq : range (P.link.plane i) = picture '' range (P.link.curve i) := by
        rw [← range_comp]
        rfl
      exact eq ▸ ((P.link.isCompact_range_curve i).image continuous_picture).isClosed.isOpen_compl
    · intro i
      apply ((P.link.smooth_plane i).differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank
      norm_num [Complex.finrank_real_complex]
  have op := U.isOpen_pictureInterior.sdiff (P.graph.surface.isCompact.image continuous_picture).isClosed
  obtain ⟨z,hz,out⟩ := dense.inter_open_nonempty _ op gap
  have clear : z ∉ picture '' S := by
    rintro ⟨_,⟨a,rfl⟩ | hg,e⟩
    · exact mem_iInter.mp out a.1 ⟨a.2.val,e⟩
    · exact hz.2 ⟨_,hg,e⟩
  have nh := (U.isOpen_pictureInterior.sdiff closed.isClosed).mem_nhds (x := z) ⟨hz.1,clear⟩
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp nh
  refine ⟨⟨z,r,pos,fun a ↦ ?_,fun p hp ↦ ?_⟩,fun _ h ↦ (sub h).1⟩
  · exact lt_of_not_ge fun le ↦ (sub (show picture (P.link.lifted a) ∈ closedBall z r from le)).2
      ⟨_,Or.inl ⟨a,rfl⟩,rfl⟩
  · exact lt_of_not_ge fun le ↦ (sub (show picture p ∈ closedBall z r from le)).2 ⟨_,Or.inr hp,rfl⟩

private theorem exists_motion_in_empty_window (U : TwistCylinder)
    (empty : Disjoint (range P.link.lifted ∪ P.graph.surface.support) U.window)
    (disk : P.SeparatedDisk) (small : closedBall disk.center disk.radius ⊆ U.pictureInterior) :
    ∃ J : SpaceIsotopy,
      (∀ t p, p ∈ range P.link.lifted ∪ P.graph.surface.support → J.forward (t,p) = p) ∧
      ∀ s, J.forward (1,(P.insertKirbyCircle disk .positive).link.curve 0 s) = U.meridian s := by
  obtain ⟨b,onDisk,offDisk⟩ := disk.exists_cutoff
  let v : Space := (0,U.center.im,0)
  let lift := SurgeryPair.SeparatedDisk.liftDisk b U.center.im
  let c := TwistCylinder.roundCore disk.center disk.radius
  have raised s : lift.forward (1,(P.insertKirbyCircle disk .positive).link.curve 0 s) = c s + v := by
    let z := circleMap disk.center disk.radius s
    have hb := onDisk z (sphere_subset_closedBall (circleMap_mem_sphere _ disk.positive.le s))
    change (z.re,-(0 : ℝ)+1*U.center.im*b (SurgeryPair.SeparatedDisk.project (z.re,-(0:ℝ),z.im)),z.im) =
      (z.re,0,z.im) + (0,U.center.im,0)
    have ep : SurgeryPair.SeparatedDisk.project (z.re,-(0:ℝ),z.im) = z := Complex.ext rfl rfl
    rw [ep,hb]
    simp
  obtain ⟨I,move⟩ := U.exists_affine_meridian_motion disk.center disk.radius disk.positive
  let w (t : ℝ) := (1-smoothTransition t) • v
  have sw : ContDiff ℝ ∞ w := (contDiff_const.sub smoothTransition.contDiff).smul contDiff_const
  let A : SpaceIsotopy := {
    forward p := I.forward (p.1,p.2-v) + w p.1
    backward p := I.backward (p.1,p.2-w p.1) + v
    smooth := (I.smooth.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add (sw.comp contDiff_fst)
    smooth_inv := (I.smooth_inv.comp (contDiff_fst.prodMk (contDiff_snd.sub (sw.comp contDiff_fst)))).add contDiff_const
    left_inv t ht p := by simp only [add_sub_cancel_right,I.left_inv t ht,sub_add_cancel]
    right_inv t ht p := by simp only [add_sub_cancel_right,I.right_inv t ht,sub_add_cancel]
    start p := by simp [I.start,w] }
  have track t s : A.forward (t,c s+v) =
      (1-smoothTransition t) • (c s+v) + smoothTransition t • U.meridian s := by
    change I.forward (t,c s + v - v) + w t = _
    rw [add_sub_cancel_right,show c s = TwistCylinder.roundCore disk.center disk.radius s from rfl,move]
    simp only [smul_add,w]
    abel
  let K := range (fun s ↦ c s+v)
  have compact : IsCompact K := by
    let R := P.insertKirbyCircle disk .positive
    have eq : K = (fun p ↦ lift.forward (1,p)) '' range (R.link.curve 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun s ↦ (raised s).symm)
    exact eq ▸ (R.link.isCompact_range_curve _).image
      (lift.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have dis : Disjoint (A.forward '' (Icc 0 1 ×ˢ K)) (range P.link.lifted ∪ P.graph.surface.support) := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨t,_⟩,⟨_,⟨s,rfl⟩⟩,rfl⟩ hp
    apply disjoint_left.mp empty hp
    rw [track]
    have init := U.at_depth_mem (small (sphere_subset_closedBall
      (circleMap_mem_sphere disk.center disk.positive.le s)))
    apply U.convex_window _ (U.meridian_mem_window s) (sub_nonneg.mpr (smoothTransition.le_one t))
      (smoothTransition.nonneg t) (sub_add_cancel ..)
    simpa only [c,TwistCylinder.roundCore,v,Prod.mk_add_mk,add_zero,zero_add] using init
  obtain ⟨J,B,_,away,endpoint,fix⟩ := A.exists_compactly_supported_endpoint_avoiding compact
    (SurgeryPair.SeparatedDisk.compact_pair P).isClosed dis
  refine ⟨lift.trans J,fun t p hp ↦ ?_,fun s ↦ ?_⟩
  · have eq : lift.forward (t,p) = p := by simp [lift,SurgeryPair.SeparatedDisk.liftDisk,offDisk _ hp]
    change J.forward (t,lift.forward (t,p)) = _
    rw [eq]
    exact fix t p fun h ↦ disjoint_left.mp away h hp
  · change J.forward (1,lift.forward (1,_)) = _
    rw [raised,endpoint _ (mem_range_self s),track]
    simp

private def reverseReplacement {G H : ColoredRibbonSurface C [] []} {R : Space → Space → Prop}
    (g : ColoredReplacement R G H) : ColoredReplacement (fun x y ↦ R y x) H G where
  bands := g.bands.symm
  annuli := g.annuli.symm
  coupons := g.coupons.symm
  band_patch j u hu := by obtain ⟨i,rfl⟩ := g.bands.surjective j; simpa using g.band_patch i u hu
  band_direction j := by obtain ⟨i,rfl⟩ := g.bands.surjective j; simpa using (g.band_direction i).symm
  band_color j := by obtain ⟨i,rfl⟩ := g.bands.surjective j; simpa using (g.band_color i).symm
  annulus_patch j u hu := by obtain ⟨i,rfl⟩ := g.annuli.surjective j; simpa using g.annulus_patch i u hu
  annulus_direction j := by obtain ⟨i,rfl⟩ := g.annuli.surjective j; simpa using (g.annulus_direction i).symm
  annulus_color j := by obtain ⟨i,rfl⟩ := g.annuli.surjective j; simpa using (g.annulus_color i).symm
  coupon_patch j u hu := by obtain ⟨i,rfl⟩ := g.coupons.surjective j; simpa using g.coupon_patch i u hu
  coupon_boundary j e := by obtain ⟨i,rfl⟩ := g.coupons.surjective j; simpa using (g.coupon_boundary i e).symm
  coupon_color j := by
    obtain ⟨i,rfl⟩ := g.coupons.surjective j
    rw [Equiv.symm_apply_apply]
    exact (g.coupon_color i).symm

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I]
  (F : TuraevColors K C I)

namespace FennRourkeInsertion

/-- The unnormalized insertion factor for an empty cylinder with a free point
in the projection of its interior. The exterior link may cross the projected
meridian. Any family of old drawings can be used. -/
theorem exists_kirbySum_eq_of_empty_window (h : FennRourkeInsertion P Q)
    (empty : Disjoint (range P.link.lifted ∪ P.graph.surface.support) h.cylinder.window)
    (gap : ∃ z : ℂ, |z.re-h.cylinder.center.re| < h.cylinder.radius ∧
      z.im ∈ Ioo h.cylinder.bottom h.cylinder.top ∧
      ∀ p ∈ P.graph.surface.support, (⟨p.1,p.2.2⟩ : ℂ) ≠ z)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)) :
    ∃ q : (c : Fin (m+1) → I) → ColoredSurgeryProjection Q (F.obj ∘ c),
      kirbySum F q = F.framedUnknotSum 1 * kirbySum F p := by
  obtain ⟨z,hx,hz,off⟩ := gap
  obtain ⟨disk,small⟩ := exists_picture_disk (P := P) h.cylinder
    ⟨z,⟨hx,hz⟩,fun ⟨x,hm,e⟩ ↦ off x hm e⟩
  obtain ⟨J,fixed,mer⟩ := exists_motion_in_empty_window h.cylinder empty disk small
  let R := P.insertKirbyCircle disk .positive
  let g := reverseReplacement h.graph_pieces
  have inv {x y : Space} (e : x = J.forward (1,y)) : y = J.symm.forward (1,x) := by
    rw [e]
    exact (J.left_inv 1 ⟨zero_le_one,le_rfl⟩ y).symm
  have patch {x y : Space} (rel : h.cylinder.replaces y x) (hy : y ∈ P.graph.surface.support) :
      y = J.symm.forward (1,x) :=
    inv ((rel.2 (disjoint_left.mp empty (.inr hy))).trans (fixed 1 y (.inr hy)).symm)
  let g' : ColoredReplacement (fun x y ↦ y = J.symm.forward (1,x)) Q.graph R.graph :=
    { g with
      band_patch := fun i u hu ↦ patch (g.band_patch i u hu) (P.graph.surface.band_subset _ ⟨u,hu,rfl⟩)
      annulus_patch := fun i u hu ↦ patch (g.annulus_patch i u hu) (P.graph.surface.annulus_subset _ ⟨u,hu,rfl⟩)
      coupon_patch := fun i u hu ↦ patch (g.coupon_patch i u hu) (P.graph.surface.coupon_subset _ ⟨u,hu,rfl⟩) }
  let r : AngularReparametrization := ⟨id,contDiff_id,fun t ↦ by simp,fun _ ↦ rfl⟩
  have curve (j : Fin (m+1)) (s : ℝ) :
      R.link.curve (h.components.symm j) (r.angle s) = J.symm.forward (1,Q.link.curve j s) := by
    obtain ⟨i,rfl⟩ := h.components.surjective j
    rw [h.components.symm_apply_apply]
    apply inv
    cases i using Fin.cases with
    | zero => exact (h.meridian_curve s).trans (mer s).symm
    | succ i =>
      exact (h.curves_eq_of_empty empty i s).trans
        (fixed 1 _ (.inl (P.link.range_curve_subset_range_lifted i ⟨s,rfl⟩))).symm
  have frame (j : Fin (m+1)) : R.link.framing (h.components.symm j) = Q.link.framing j := by
    obtain ⟨i,rfl⟩ := h.components.surjective j
    rw [h.components.symm_apply_apply]
    cases i using Fin.cases with
    | zero => exact h.meridian_framing.symm
    | succ i =>
      change P.link.framing i = _
      have outside : Disjoint (range (P.link.curve i)) h.cylinder.window :=
        empty.mono_left (P.link.range_curve_subset_range_lifted i |>.trans subset_union_left)
      simpa only [h.meridian_linkingMatrix_eq_zero outside,zero_pow (by decide : 2 ≠ 0),add_zero]
        using (h.framings i).symm
  obtain ⟨a,ha⟩ := exists_kirbySum_insertKirbyCircle F p disk .positive
  obtain ⟨q,hq⟩ := exists_kirbySum_eq_of_labeledSpaceIsotopy J.symm h.components.symm (fun _ ↦ r)
    g' curve frame F a
  exact ⟨q,hq.trans ha⟩

/-- For a framed link without a retained graph, every spatially empty window
satisfies the insertion clause of the local-sum criterion. -/
theorem exists_drawings_of_empty_link_window (h : FennRourkeInsertion P Q)
    (empty : Disjoint (range P.link.lifted) h.cylinder.window)
    (graph : P.graph.surface.support = ∅)
    (slice : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
      (q : (c : Fin (m+1) → I) → ColoredSurgeryProjection Q (F.obj ∘ c)),
      kirbySum F q = F.framedUnknotSum 1 * kirbySum F p := by
  classical
  let p (c : Fin m → I) := (P.exists_coloredSurgeryProjection (F.obj ∘ c) slice).some
  refine ⟨p,h.exists_kirbySum_eq_of_empty_window F (by simpa [graph] using empty) ?_ p⟩
  refine ⟨⟨h.cylinder.center.re,(h.cylinder.bottom+h.cylinder.top)/2⟩,?_,?_,?_⟩
  · simpa using h.cylinder.radius_pos
  · exact ⟨by dsimp; linarith [h.cylinder.height_pos],by dsimp; linarith [h.cylinder.height_pos]⟩
  · simp [graph]

end FennRourkeInsertion

end Turaev94.KirbyCalculus
