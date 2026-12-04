/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowFraming
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeProfile
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionNeighborhoods
import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink

/-!
# Transport of complete annular charts through the twist

The open complement of the lateral collar contains both the old cores and
the retained ribbons. On this complement the turning map has a smooth local
inverse. It carries sufficiently thin framed annuli to disjoint embedded
annuli on the new cores, rotates every point inside the cylinder, and fixes
the parameterized exterior of every ribbon. The new meridian has a disjoint
annular neighborhood with its prescribed positive framing.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function Filter Topology
open scoped ContDiff

noncomputable section

namespace TwistCylinder

private def turnDomain (U : TwistCylinder) : Set Space :=
  {p | ‖U.displacement p‖ < U.radius} ∪ U.windowᶜ

private theorem isOpen_turnDomain (U : TwistCylinder) : IsOpen U.turnDomain :=
  (isOpen_lt U.smooth_displacement.continuous.norm continuous_const).union U.isClosed_window.isOpen_compl

private def radialWeight (U : TwistCylinder) (p : Space) :=
  smoothTransition (((2*U.radius)^2 - ‖U.displacement p‖^2)/(3*U.radius^2))

private theorem smooth_radialWeight (U : TwistCylinder) : ContDiff ℝ ∞ U.radialWeight := by
  unfold radialWeight
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  exact smoothTransition.contDiff.comp (by dsimp [displacement]; fun_prop)

private def extendTurn (U : TwistCylinder) (inverse : Bool) (p : Space) : Space :=
  p + U.radialWeight p •
    (U.rotateBy (if inverse then -U.angle p.2.2 else U.angle p.2.2) p - p)

private theorem smooth_extendTurn (U : TwistCylinder) (b : Bool) : ContDiff ℝ ∞ (U.extendTurn b) := by
  have h := U.smooth.comp (contDiff_snd.comp (contDiff_snd (F := ℝ × ℝ) (E := ℝ)))
  cases b <;> apply contDiff_id.add (U.smooth_radialWeight.smul (_ : ContDiff ℝ ∞ _))
  · exact (U.smooth_rotateBy.comp (h.prodMk contDiff_id)).sub contDiff_id
  · exact (U.smooth_rotateBy.comp (h.neg.prodMk contDiff_id)).sub contDiff_id

private theorem extendTurn_inner (U : TwistCylinder) (b : Bool) {p : Space}
    (hr : ‖U.displacement p‖ < U.radius) : U.extendTurn b p =
      U.rotateBy (if b then -U.angle p.2.2 else U.angle p.2.2) p := by
  have wt : U.radialWeight p = 1 := smoothTransition.one_of_one_le ((le_div_iff₀
    (by positivity [U.radius_pos] : 0 < 3*U.radius^2)).mpr (by
      nlinarith [sq_lt_sq' (by linarith [U.radius_pos,norm_nonneg (U.displacement p)]) hr]))
  simp [extendTurn,wt]

private theorem extendTurn_exterior (U : TwistCylinder) (b : Bool) {p : Space} (hp : p ∉ U.window) :
    U.extendTurn b p = p := by
  by_cases radius : ‖U.displacement p‖ ≤ 2*U.radius
  · have out : p.2.2 ∉ Icc U.bottom U.top := fun h ↦ hp ⟨radius,h⟩
    have rot : U.rotateBy (if b then -U.angle p.2.2 else U.angle p.2.2) p = p := by
      rcases not_and_or.mp out with lo | hi
      · rw [U.below _ (le_of_not_ge lo)]
        simp [U.rotateBy_zero]
      · rw [U.above _ (le_of_not_ge hi)]
        cases b <;> simp [rotateBy,displacement,circleMap_zero_re,circleMap_zero_im,Complex.mul_re,Complex.mul_im]
    simp [extendTurn,rot]
  · have wt : U.radialWeight p = 0 := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith [U.radius_pos]) (le_of_not_ge radius) 2))
      (by positivity))
    simp [extendTurn,wt]

private theorem undo_extendTurn (U : TwistCylinder) {p : Space} (hp : p ∈ U.turnDomain) :
    U.extendTurn true (U.extendTurn false p) = p := by
  by_cases hw : p ∈ U.window
  · have hr := hp.resolve_right (fun n ↦ n hw)
    rw [U.extendTurn_inner false hr]
    rw [U.extendTurn_inner true ((U.norm_displacement_rotateBy ..).trans_lt hr)]
    change U.rotateBy (-U.angle p.2.2) (U.rotateBy (U.angle p.2.2) p) = p
    rw [U.rotateBy_add,neg_add_cancel,U.rotateBy_zero]
  · rw [U.extendTurn_exterior false hw,U.extendTurn_exterior true hw]

private theorem extendTurn_injOn (U : TwistCylinder) : InjOn (U.extendTurn false) U.turnDomain :=
  fun _ hp _ hq eq ↦ (U.undo_extendTurn hp).symm.trans
    ((congrArg (U.extendTurn true) eq).trans (U.undo_extendTurn hq))

private theorem replaces_extendTurn (U : TwistCylinder) {p : Space} (hp : p ∈ U.turnDomain) :
    U.replaces p (U.extendTurn false p) :=
  ⟨fun hw ↦ U.extendTurn_inner false (hp.resolve_right (fun n ↦ n hw)),U.extendTurn_exterior false⟩

private theorem extendTurn_avoids_meridian (U : TwistCylinder) {p : Space} (hp : p ∈ U.turnDomain)
    (t : ℝ) : U.extendTurn false p ≠ U.meridian t := by
  by_cases hw : p ∈ U.window
  · rw [(U.replaces_extendTurn hp).1 hw]
    exact (U.meridian_ne_rotate t p (hp.resolve_right (fun n ↦ n hw))).symm
  · rw [U.extendTurn_exterior false hw]
    exact fun e ↦ hw (e ▸ U.meridian_mem_window t)

private def turnAnnulus (U : TwistCylinder) (A : Annulus) (sub : A.support ⊆ U.turnDomain) : Annulus where
  param := U.extendTurn false ∘ A.param
  smooth := (U.smooth_extendTurn false).comp A.smooth
  periodic r hr s := congrArg (U.extendTurn false) (A.periodic r hr s)
  increasing := A.increasing
  embedding p hp q hq e := A.embedding hp hq (U.extendTurn_injOn
    (sub ⟨p,⟨Ico_subset_Icc_self hp.1,hp.2⟩,rfl⟩) (sub ⟨q,⟨Ico_subset_Icc_self hq.1,hq.2⟩,rfl⟩) e)
  immersion p hp := by
    let f := U.extendTurn false
    let g := U.extendTurn true
    have hl : g ∘ f =ᶠ[𝓝 (A.param p)] id := by
      filter_upwards [U.isOpen_turnDomain.mem_nhds (sub ⟨p,hp,rfl⟩)] with x hx
      exact U.undo_extendTurn hx
    have hd := hl.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ ((U.smooth_extendTurn true).differentiable (by simp) _)
      ((U.smooth_extendTurn false).differentiable (by simp) _),fderiv_id] at hd
    have left : LeftInverse (fderiv ℝ g (f (A.param p))) (fderiv ℝ f (A.param p)) :=
      fun v ↦ DFunLike.congr_fun hd v
    rw [fderiv_comp _ ((U.smooth_extendTurn false).differentiable (by simp) _)
      (A.smooth.differentiable (by simp) _)]
    exact left.injective.comp (A.immersion p hp)

end TwistCylinder

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

private theorem pair_subset_turnDomain :
    range P.link.lifted ∪ P.graph.surface.support ⊆ h.cylinder.turnDomain := by
  obtain ⟨r,_,small,bound⟩ := h.exists_inner_radius
  intro p hp
  by_cases hw : p ∈ h.cylinder.window
  · exact .inl ((bound p ⟨hp,hw⟩).trans_lt small)
  · exact .inr hw

private theorem agrees_with_turn {x y : Space} (old : x ∈ range P.link.lifted ∪ P.graph.surface.support)
    (rel : h.cylinder.replaces x y) : y = h.cylinder.extendTurn false x := by
  have ext := h.cylinder.replaces_extendTurn (h.pair_subset_turnDomain old)
  by_cases hx : x ∈ h.cylinder.window
  · exact (rel.1 hx).trans (ext.1 hx).symm
  · exact (rel.2 hx).trans (ext.2 hx).symm

private theorem graph_support_extendTurn :
    Q.graph.surface.support = h.cylinder.extendTurn false '' P.graph.surface.support := by
  let g := h.graph_pieces
  let a : ColoredReplacement (fun x y ↦ y = h.cylinder.extendTurn false x) P.graph Q.graph :=
    { g with
      band_patch := fun i u hu ↦ h.agrees_with_turn (.inr (.inl (.inl (mem_iUnion.mpr ⟨i,u,hu,rfl⟩))))
        (g.band_patch i u hu)
      annulus_patch := fun i u hu ↦ h.agrees_with_turn (.inr (.inl (.inr (mem_iUnion.mpr ⟨i,u,hu,rfl⟩))))
        (g.annulus_patch i u hu)
      coupon_patch := fun i u hu ↦ h.agrees_with_turn (.inr (.inr (mem_iUnion.mpr ⟨i,u,hu,rfl⟩)))
        (g.coupon_patch i u hu) }
  exact a.image_support.symm

/-- Old and turned annuli with the same chart parameters on the exterior.
The old annuli have their prescribed absolute framings and the local
blackboard normal. A separate positive annulus lies on the actual meridian. -/
theorem exists_annuli_replacing_in_window :
    ∃ (A B : Fin m → Annulus) (M : Annulus) (ε : Fin m → ℝ),
      Pairwise (fun i j ↦ Disjoint (A i).support (A j).support) ∧
      Pairwise (fun i j ↦ Disjoint (B i).support (B j).support) ∧
      M.increasing = true ∧ Disjoint M.support Q.graph.surface.support ∧ M.support ⊆ interior h.cylinder.window ∧
      (∀ t, directedCircle M t = h.cylinder.meridian t) ∧
      (M.parallelCurve 1).HasLinkingNumber (M.parallelCurve 0) 1 ∧
      ∀ i, 0 < ε i ∧ (A i).increasing = true ∧ (B i).increasing = true ∧
        Disjoint (A i).support P.graph.surface.support ∧ Disjoint (B i).support Q.graph.surface.support ∧
        Disjoint (B i).support M.support ∧
        (∀ t, (A i).param (t/(2*π),1/2) = P.link.curve i t ∧
          (B i).param (t/(2*π),1/2) = Q.link.curve (h.components i.succ) t) ∧
        ((A i).parallelCurve 1).HasLinkingNumber ((A i).parallelCurve 0) (P.link.framing i) ∧
        (∀ x ∈ (A i).support ∩ h.cylinder.window, ‖h.cylinder.displacement x‖ < h.cylinder.radius) ∧
        (∀ u ∈ unitSquare, h.cylinder.replaces ((A i).param u) ((B i).param u)) ∧
        ∀ t, P.link.curve i t ∈ h.cylinder.window → ∀ y : ℝ,
          (A i).param (t/(2*π),y) = P.link.curve i t + (ε i*(y-1/2)) •
            (-(deriv (P.link.plane i) t).im / ‖deriv (P.link.plane i) t‖,0,
              (deriv (P.link.plane i) t).re / ‖deriv (P.link.plane i) t‖) := by
  let U := h.cylinder
  let f := U.extendTurn false
  obtain ⟨O,nb,sep⟩ := P.exists_disjoint_component_neighborhoods
  have coreSub (i) : range (P.link.curve i) ⊆ O i ∩ U.turnDomain :=
    subset_inter (nb i).2.1 (P.link.range_curve_subset_range_lifted i |>.trans
      (subset_union_left.trans h.pair_subset_turnDomain))
  choose A ε pos inc sub core lk normal using fun i ↦
    h.strands.exists_framed_annulus_in_window_neighborhood i _ ((nb i).1.inter U.isOpen_turnDomain) (coreSub i)
  have dom i : (A i).support ⊆ U.turnDomain := (sub i).trans inter_subset_right
  let B i := U.turnAnnulus (A i) (dom i)
  have image i : (B i).support = f '' (A i).support := (image_image f (A i).param unitSquare).symm
  have sepA : Pairwise (fun i j ↦ Disjoint (A i).support (A j).support) :=
    fun i j ne ↦ (sep ne).mono ((sub i).trans inter_subset_left) ((sub j).trans inter_subset_left)
  have liftDis {S T : Set Space} (s : S ⊆ U.turnDomain) (t : T ⊆ U.turnDomain) (d : Disjoint S T) :
      Disjoint (f '' S) (f '' T) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp d hx (U.extendTurn_injOn (t hy) (s hx) eq ▸ hy)
  have graphA i : Disjoint (A i).support P.graph.surface.support :=
    (nb i).2.2.mono_left ((sub i).trans inter_subset_left)
  have graphB i : Disjoint (B i).support Q.graph.surface.support := by
    rw [image,h.graph_support_extendTurn]
    exact liftDis (dom i) (subset_union_right.trans h.pair_subset_turnDomain) (graphA i)
  let S := Q.graph.surface.support ∪ ⋃ i, (B i).support
  have op : IsOpen Sᶜ := (Q.graph.surface.isCompact.union
    (isCompact_iUnion fun i ↦ (B i).isCompact_support)).isClosed.isOpen_compl
  let j := h.components 0
  have away : range (Q.link.curve j) ⊆ Sᶜ := by
    rintro _ ⟨t,rfl⟩ (hg|hb)
    · exact disjoint_left.mp Q.disjoint (Q.link.range_curve_subset_range_lifted j (mem_range_self t)) hg
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hb
      rw [image] at hi
      obtain ⟨p,hp,eq⟩ := hi
      exact U.extendTurn_avoids_meridian (dom i hp) t (eq.trans (h.meridian_curve t))
  have merInside (t : ℝ) : U.meridian t ∈ interior U.window := by
    let W := {x : Space | ‖U.displacement x‖ < 2*U.radius} ∩ {x : Space | x.2.2 ∈ Ioo U.bottom U.top}
    have openW : IsOpen W := (isOpen_lt U.smooth_displacement.continuous.norm continuous_const).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
    apply interior_mono (show W ⊆ U.window from fun _ h ↦ ⟨h.1.le,Ioo_subset_Icc_self h.2⟩)
    rw [openW.interior_eq]
    refine ⟨?_,U.meridian_height t⟩
    change ‖circleMap U.center U.radius t-U.center‖ < _
    rw [circleMap_sub_center,norm_circleMap_zero,abs_of_pos U.radius_pos]
    linarith [U.radius_pos]
  obtain ⟨M,δ,dpos,minc,msub,mchart,mcore,_⟩ := Q.link.exists_annulus j
    (Q.link.framing j - Q.link.writhe j) (Sᶜ ∩ interior U.window) (op.inter isOpen_interior)
    (subset_inter away (by rintro _ ⟨t,rfl⟩; exact (h.meridian_curve t).symm ▸ merInside t))
  have mlk := Q.link.hasLinkingNumber_transported_strip j M SpaceIsotopy.refl dpos mchart 1 0 zero_lt_one
  refine ⟨A,B,M,ε,sepA,fun i j ne ↦ ?_,minc,?_,msub.trans inter_subset_right,fun t ↦ (mcore t).trans (h.meridian_curve t),
    h.meridian_framing ▸ mlk,fun i ↦ ⟨pos i,inc i,inc i,graphA i,graphB i,?_,fun t ↦ ?_,lk i,
      fun _ hx ↦ (dom i hx.1).resolve_right (fun n ↦ n hx.2),fun p hp ↦ U.replaces_extendTurn (dom i ⟨p,hp,rfl⟩),normal i⟩⟩
  · change Disjoint (B _).support (B _).support
    rw [image,image]
    exact liftDis (dom i) (dom j) (sepA ne)
  · exact disjoint_left.mpr fun _ hm hg ↦ (msub hm).1 (.inl hg)
  · exact disjoint_left.mpr fun _ hb hm ↦ (msub hm).1 (.inr (mem_iUnion.mpr ⟨i,hb⟩))
  · refine ⟨core i t,?_⟩
    change f ((A i).param _) = _
    rw [core]
    exact (h.agrees_with_turn (.inl (P.link.range_curve_subset_range_lifted i (mem_range_self t)))
      (h.replaces_curve i t)).symm

end FennRourkeInsertion

end
end Turaev94.KirbyCalculus
