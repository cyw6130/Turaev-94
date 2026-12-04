/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeExterior
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Mathlib.Topology.Connected.Clopen

/-!
# Component labels of the strands in a Fenn–Rourke window

The vertical-section hypothesis describes the union of all surgery cores.
Each vertical interval is connected and the individual cores are disjoint
closed subsets. Thus a single component contains the entire interval.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Filter Topology
open scoped ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {U : TwistCylinder} (V : VerticalStrands P U)

namespace VerticalStrands

/-- Every vertical fiber belongs to one surgery component throughout the
closed height interval of the twist cylinder. -/
theorem existsUnique_component (a : Fin V.linkStrands) : ∃! i : Fin m,
    ∀ z ∈ Icc U.bottom U.top, ((V.position a).re,(V.position a).im,z) ∈ range (P.link.curve i) := by
  let p (z : ℝ) : Space := ((V.position a).re,(V.position a).im,z)
  let L := p '' Icc U.bottom U.top
  have cont : Continuous p := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have conn : _root_.IsPreconnected L := isPreconnected_Icc.image p cont.continuousOn
  have cover (x : Space) (hx : x ∈ L) : ∃ i, x ∈ range (P.link.curve i) := by
    obtain ⟨z,hz,rfl⟩ := hx
    have inside : p z ∈ U.window := by
      refine ⟨?_,hz⟩
      change ‖(V.position a) - U.center‖ ≤ _
      rw [← dist_eq_norm]
      linarith [V.link_inside a,U.radius_pos]
    obtain ⟨⟨i,t⟩,he⟩ := (V.link_section _ inside).mpr ⟨a,Complex.eta _⟩
    exact ⟨i,t,he⟩
  have hit : p U.bottom ∈ L := mem_image_of_mem _ (left_mem_Icc.mpr U.height_pos.le)
  obtain ⟨i,hi⟩ := cover _ hit
  let other := ⋃ j : {k : Fin m // k ≠ i}, range (P.link.curve j.val)
  have disj : Disjoint (range (P.link.curve i)) other := disjoint_iUnion_right.mpr
    (fun j ↦ P.link.pairwise_disjoint_range_curve j.2.symm)
  have hc : L ⊆ range (P.link.curve i) ∪ other := by
    intro x hx
    obtain ⟨j,hj⟩ := cover x hx
    by_cases h : j = i
    · exact .inl (h ▸ hj)
    · exact .inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have sides := isPreconnected_iff_subset_of_disjoint_closed.mp conn _ _
    (P.link.isCompact_range_curve i).isClosed
    (isClosed_iUnion_of_finite fun (j : {k : Fin m // k ≠ i}) ↦ (P.link.isCompact_range_curve j.val).isClosed) hc
    (by rw [disj.inter_eq,inter_empty])
  have left := sides.resolve_right (fun h ↦ disjoint_left.mp disj hi (h hit))
  refine ⟨i,fun z hz ↦ left (mem_image_of_mem _ hz),fun j hj ↦ ?_⟩
  by_contra ne
  exact disjoint_left.mp (P.link.pairwise_disjoint_range_curve ne) (hj _ (left_mem_Icc.mpr U.height_pos.le)) hi

/-- A component meets the cylinder exactly when it meets one of the prescribed
vertical fibers on the bottom face. -/
theorem not_disjoint_window_iff (i : Fin m) :
    ¬ Disjoint (range (P.link.curve i)) U.window ↔
      ∃ a : Fin V.linkStrands, ((V.position a).re,(V.position a).im,U.bottom) ∈ range (P.link.curve i) := by
  constructor
  · intro meet
    obtain ⟨x,hi,hw⟩ := not_disjoint_iff.mp meet
    obtain ⟨a,ha⟩ := (V.link_section x hw).mp (P.link.range_curve_subset_range_lifted i hi)
    obtain ⟨j,owns,_⟩ := V.existsUnique_component a
    have eq : x = ((V.position a).re,(V.position a).im,x.2.2) :=
      Prod.ext (congrArg Complex.re ha) (Prod.ext (congrArg Complex.im ha) rfl)
    have same : i = j := by
      by_contra ne
      exact disjoint_left.mp (P.link.pairwise_disjoint_range_curve ne) hi (eq ▸ owns _ hw.2)
    exact ⟨a,same ▸ owns _ (left_mem_Icc.mpr U.height_pos.le)⟩
  · rintro ⟨a,ha⟩
    apply not_disjoint_iff.mpr
    refine ⟨_,ha,?_,left_mem_Icc.mpr U.height_pos.le⟩
    change ‖(V.position a) - U.center‖ ≤ _
    rw [← dist_eq_norm]
    linarith [V.link_inside a,U.radius_pos]

/-- At an interior height the transverse position of a core on a prescribed
vertical strand is locally constant, and its height is a regular coordinate. -/
theorem eventually_eq_position_and_deriv_height_ne (i : Fin m) (u : ℝ) (a : Fin V.linkStrands)
    (xy : (⟨(P.link.curve i u).1,(P.link.curve i u).2.1⟩ : ℂ) = V.position a)
    (height : (P.link.curve i u).2.2 ∈ Ioo U.bottom U.top) :
    (∀ᶠ v in 𝓝 u, (⟨(P.link.curve i v).1,(P.link.curve i v).2.1⟩ : ℂ) = V.position a) ∧
      deriv (fun v ↦ (P.link.curve i v).2.2) u ≠ 0 := by
  let w (v : ℝ) := (⟨(P.link.curve i v).1,(P.link.curve i v).2.1⟩ : ℂ)
  have cc := (P.link.contDiff_curve i).continuous
  have wc : Continuous w := by
    simp only [w,Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp cc.fst).add ((Complex.continuous_ofReal.comp cc.snd.fst).mul continuous_const)
  have near : ∀ᶠ v in 𝓝 u, P.link.curve i v ∈ U.window := by
    have small : dist (w u) U.center < 2*U.radius := by
      rw [show w u = V.position a from xy]
      linarith [V.link_inside a,U.radius_pos]
    filter_upwards [(wc.dist continuous_const).continuousAt.eventually_lt_const small,
      cc.snd.snd.continuousAt (isOpen_Ioo.mem_nhds height)] with v hv hh
    exact ⟨(dist_eq_norm (w v) U.center) ▸ hv.le,Ioo_subset_Icc_self hh⟩
  let rest := V.position '' ({a}ᶜ : Set (Fin V.linkStrands))
  have closed : IsClosed rest := (Set.toFinite _).isClosed
  have no : w u ∉ rest := by
    rintro ⟨b,hb,eq⟩
    exact hb (V.position_injective (eq.trans xy))
  have flat : ∀ᶠ v in 𝓝 u, w v = V.position a := by
    filter_upwards [near,wc.continuousAt (closed.isOpen_compl.mem_nhds no)] with v hv apart
    obtain ⟨b,hb⟩ := (V.link_section _ hv).mp (P.link.range_curve_subset_range_lifted i (mem_range_self v))
    by_cases e : b = a
    · exact e ▸ hb
    · exact (apart ⟨b,e,hb.symm⟩).elim
  refine ⟨flat,?_⟩
  have fx : (fun v ↦ (P.link.plane i v).re) =ᶠ[𝓝 u] (fun _ ↦ (V.position a).re) :=
    flat.mono (fun v hv ↦ (show (w v).re = _ from congrArg Complex.re hv))
  have d := (P.link.smooth_plane i).differentiable (by simp) u
  have re := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u d.hasDerivAt).deriv
  have im := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u d.hasDerivAt).deriv
  have zero : deriv (fun v ↦ (P.link.plane i v).re) u = 0 := fx.deriv_eq.trans (deriv_const ..)
  exact fun hz ↦ P.link.regular i u (Complex.ext (re.symm.trans zero) (im.symm.trans hz))

end VerticalStrands

variable {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)

/-- An arbitrary colored bundle and at most one vertical surgery strand
give the positive signature shift, for every total number of components. -/
theorem FennRourkeInsertion.signature_eq_add_one_of_le_one_linkStrand (hs : h.strands.linkStrands ≤ 1) :
    Q.link.signature = P.link.signature + 1 := by
  apply h.signature_eq_add_one_of_pairwise_exterior
  intro i j ne
  by_contra! both
  obtain ⟨a,ha⟩ := (h.strands.not_disjoint_window_iff i).mp both.1
  obtain ⟨b,hb⟩ := (h.strands.not_disjoint_window_iff j).mp both.2
  have eq : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
  exact disjoint_left.mp (P.link.pairwise_disjoint_range_curve ne) ha (eq ▸ hb)

end Turaev94.KirbyCalculus
