/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.RadialMotion
public import Turaev94.KirbyCalculus.InvarianceProofs.MatchedFraming
import all Turaev94.KirbyCalculus.InvarianceProofs.BoundaryDirection
import all Turaev94.KirbyCalculus.InvarianceProofs.SlabLocalization

/-!
# Aligning annular cores relative to both boundary circles

In overlapping blackboard charts an interior point has interior radial coordinate
in either chart. A small depth displacement of the boundary therefore leaves both
cores fixed. Conjugating a localized core motion by this displacement makes it
stationary on the original boundary throughout the isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open KirbyCalculus Set Function Filter Topology Real
open scoped ContDiff

private abbrev Plane := ℝ × ℝ

private theorem picture_chart (A : Annulus) (bb : A.IsBlackboard) {u : Plane} (hu : u ∈ unitSquare) :
    ∃ h : OpenPartialHomeomorph Plane Plane, (∀ x, h x = picture (A.param x)) ∧ u ∈ h.source := by
  let f := picture ∘ A.param
  have smooth : ContDiff ℝ ∞ f := (contDiff_fst.prodMk contDiff_snd.snd).comp A.smooth
  obtain ⟨e,he⟩ := A.isInvertible_fderiv_picture bb hu
  have der := smooth.contDiffAt (x := u) |>.hasStrictFDerivAt_fderiv (by simp)
  rw [← he] at der
  exact ⟨der.toOpenPartialHomeomorph f,fun _ ↦ rfl,der.mem_toOpenPartialHomeomorph_source⟩

/-- The planar chart transition sends interior radial levels to interior radial levels,
including at the angular seam of either parametrization. -/
theorem interior_radial_of_support_subset (A B : Annulus) (bbA : A.IsBlackboard) (bbB : B.IsBlackboard)
    (sub : A.support ⊆ B.support) {u v : ℝ × ℝ} (hu : u ∈ unitSquare) (hv : v ∈ unitSquare)
    (inner : u.2 ∈ Ioo (0 : ℝ) 1) (eq : A.param u = B.param v) : v.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a,ha,sa⟩ := A.picture_chart bbA hu
  obtain ⟨b,hb,sb⟩ := B.picture_chart bbB hv
  have same : a u = b v := by rw [ha,hb,eq]
  let g := a.symm ∘ b
  have tg : Tendsto g (𝓝 v) (𝓝 u) := by
    have ta := (a.continuousAt_symm (a.map_source sa)).tendsto
    rw [a.left_inv sa,same] at ta
    exact ta.comp (b.continuousAt sb).tendsto
  have near : Tendsto (fun z ↦ A.param (g z)) (𝓝 v) (𝓝 (B.param v)) := by
    rw [← eq]
    exact (A.smooth.continuous.tendsto _).comp tg
  have localRadial : ∀ᶠ z in 𝓝 v, z.2 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [near.eventually (B.eventually_sheet hv b.open_source sb),b.open_source.mem_nhds sb,
      (continuous_snd.tendsto u |>.comp tg).eventually (isOpen_Ioo.mem_nhds inner),
      (b.continuousAt sb).tendsto.eventually (same ▸ a.open_target.mem_nhds (a.map_source sa))]
      with z sheet source level target
    obtain ⟨x,hx,ex⟩ := (A.periodic _ (Ioo_subset_Icc_self level)).exists_mem_Ico₀ zero_lt_one (g z).1
    obtain ⟨w,hw,radial,point⟩ := sheet (sub ⟨(x,(g z).2),⟨Ico_subset_Icc_self hx,Ioo_subset_Icc_self level⟩,ex.symm⟩)
    have he : b w = b z := by
      rw [hb,point,← ha]
      exact a.right_inv target
    exact (b.injOn hw source he) ▸ radial
  have ev := (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ ↦ (v.1,t))).tendsto v.2
  exact Icc_mem_nhds_iff.mp (ev.eventually localRadial)

private theorem core_disjoint_base (A B : Annulus) (bbA : A.IsBlackboard) (bbB : B.IsBlackboard)
    (sup : A.support ⊆ B.support) (e : Base) : Disjoint A.core (B.base e) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have inner := A.interior_radial_of_support_subset B bbA bbB sup (u := (u,1/2)) (v := (v,e.coordinate))
    ⟨hu,by norm_num⟩ ⟨hv,by cases e <;> norm_num [Base.coordinate]⟩ (by norm_num) eq.symm
  cases e <;> norm_num [Base.coordinate] at inner

private theorem mem_core (A : Annulus) (t : ℝ) : directedCircle A t ∈ A.core := by
  obtain ⟨u,hu,he⟩ := (A.periodic (1/2) (by norm_num)).exists_mem_Ico₀ zero_lt_one
    ((if A.increasing then t else -t)/(2*π))
  exact ⟨u,Ico_subset_Icc_self hu,he.symm⟩

private theorem isCompact_core (A : Annulus) : IsCompact A.core :=
  isCompact_Icc.image (A.smooth.continuous.comp (continuous_id.prodMk continuous_const))

private theorem isCompact_base (A : Annulus) (e : Base) : IsCompact (A.base e) :=
  isCompact_Icc.image (A.smooth.continuous.comp (continuous_id.prodMk continuous_const))

private theorem push_boundary (A : Annulus) (bb : A.IsBlackboard) {S U : Set Space}
    (compact : IsCompact S) (sub : S ⊆ A.support) (op : IsOpen U) (ins : S ⊆ U) :
    ∃ J : SpaceIsotopy, (∀ x ∉ U, J.forward (1,x) = x) ∧
      Disjoint ((fun x ↦ J.forward (1,x)) '' S) A.support := by
  obtain ⟨R,bound⟩ := compact.isBounded.subset_ball (0 : Space)
  let V := U ∩ Metric.ball (0 : Space) R
  obtain ⟨b,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (op.inter Metric.isOpen_ball) compact.isClosed (subset_inter ins bound)
  let f (x : Space) : Space := (0,b x,0)
  have sf : ContDiff ℝ ∞ f := contDiff_const.prodMk (smooth.prodMk contDiff_const)
  have zero (x : Space) (hx : x ∉ V) : f x = 0 := by
    have out : x ∉ Function.support b := supp.symm ▸ hx
    simp [f,notMem_support.mp out]
  have support : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : Space) R)
    (fun x hx ↦ zero x fun h ↦ hx (Metric.ball_subset_closedBall h.2))
  obtain ⟨M,hM⟩ := (support.fderiv ℝ).exists_bound_of_continuous (sf.continuous_fderiv (by simp))
  obtain ⟨δ,hδ,sep⟩ := A.exists_disjoint_depth_translates bb
  let d := min (δ/2) (1/(2*(|M|+1)))
  have pos : 0 < d := lt_min (by linarith) (by positivity)
  have ltδ : d < δ := (min_le_left ..).trans_lt (by linarith)
  have small : d*(|M|+1) ≤ 1/2 := by
    have h := min_le_right (δ/2) (1/(2*(|M|+1)))
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(|M|+1))).mp h
    dsimp [d]
    linarith
  obtain ⟨J,endpoint,fix⟩ := SpaceIsotopy.exists_of_small_displacement (fun x ↦ d • f x) (sf.const_smul _) (fun x ↦ by
    change ‖fderiv ℝ (d • f) x‖ ≤ 1/2
    rw [((sf.differentiable (by simp) x).hasFDerivAt.const_smul d).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left ((hM x).trans ((le_abs_self _).trans (by linarith))) pos.le).trans small)
  refine ⟨J,fun x hx ↦ fix _ _ (by rw [zero x (fun h ↦ hx h.1),smul_zero]),disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hit
  have atX := (one x).mp hx
  change J.forward (1,x) ∈ A.support at hit
  rw [endpoint] at hit
  have offset : d • f x = ((0,d,0) : Space) := by ext <;> simp [f,atX]
  rw [offset] at hit
  exact disjoint_left.mp (sep d (by rwa [abs_of_pos pos]) (by rwa [abs_of_pos pos])) ⟨x,sub hx,rfl⟩ hit

/-- Move between the directed cores of two positive blackboard charts of
one annulus, fixing the complement of the chosen spatial neighborhood. -/
theorem exists_isotopy_matching_directed_cores (A B : Annulus)
    (bbA : A.IsBlackboard) (bbB : B.IsBlackboard) (inc : A.increasing = true)
    (sup : A.support = B.support) (bd : A.directedBoundary = B.directedBoundary)
    {U : Set Space} (op : IsOpen U) (inside : B.support ⊆ U) :
    ∃ (L : SpaceIsotopy) (r : AngularReparametrization),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, L.forward (t,p) = p) ∧
      ∀ t, L.forward (1,directedCircle A t) = directedCircle B (r.angle t) := by
  obtain ⟨r,angle⟩ := A.exists_directedBoundary_reparametrization B bbA bbB inc sup.le bd
  let mid : Icc (0 : ℝ) 1 := ⟨1/2,by norm_num⟩
  obtain ⟨I,fi,a⟩ := A.exists_isotopy_radial_levels mid A.directedBoundaryLevel op (sup.le.trans inside)
  obtain ⟨J,fj,b⟩ := B.exists_isotopy_radial_levels B.directedBoundaryLevel mid op inside
  refine ⟨I.trans J,r,fun t ht p hp ↦ (congrArg (fun x ↦ J.forward (t,x)) (fi t ht p hp)).trans
    (fj t ht p hp),fun t ↦ ?_⟩
  have initial : directedCircle A t = A.radianCircle mid t := by simp [directedCircle,inc,Annulus.radianCircle,mid]
  change J.forward (1,I.forward (1,directedCircle A t)) = _
  rw [initial,a,← angle]
  exact b _

/-- Localize a matching of the two parametrized cores so that both boundary circles
of the sliced chart are fixed pointwise at every time. -/
theorem exists_isotopy_matching_directed_cores_rel_boundary (A B : Annulus)
    (bbA : A.IsBlackboard) (bbB : B.IsBlackboard) (inc : A.increasing = true)
    (sup : A.support = B.support) (bd : A.directedBoundary = B.directedBoundary)
    {U : Set Space} (op : IsOpen U) (sub : B.support ⊆ U) :
    ∃ (J : SpaceIsotopy) (r : AngularReparametrization),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U \ (B.base .bottom ∪ B.base .top), J.forward (t,x) = x) ∧
      ∀ s, J.forward (1,directedCircle A s) = directedCircle B (r.angle s) := by
  let S := B.base .bottom ∪ B.base .top
  have compact : IsCompact S := (B.isCompact_base _).union (B.isCompact_base _)
  have subS : S ⊆ B.support := union_subset (B.base_subset_support _) (B.base_subset_support _)
  have cores : Disjoint (A.core ∪ B.core) S := by
    apply disjoint_union_left.mpr
    exact ⟨disjoint_union_right.mpr ⟨A.core_disjoint_base B bbA bbB sup.le _,A.core_disjoint_base B bbA bbB sup.le _⟩,
      disjoint_union_right.mpr ⟨B.core_disjoint_base B bbB bbB Subset.rfl _,B.core_disjoint_base B bbB bbB Subset.rfl _⟩⟩
  obtain ⟨K,fix,sep⟩ := B.push_boundary bbB compact subS
    (op.inter (A.isCompact_core.union B.isCompact_core).isClosed.isOpen_compl)
    (fun x hx ↦ ⟨sub (subS hx),fun h ↦ disjoint_left.mp cores h hx⟩)
  let f (x : Space) := K.forward (1,x)
  let V := U \ (f '' S)
  have compact' : IsCompact (f '' S) := compact.image (K.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨J,r,stationary,matchCore⟩ := A.exists_isotopy_matching_directed_cores B bbA bbB inc sup bd
    (U := V) (op.inter compact'.isClosed.isOpen_compl)
    (fun x hx ↦ ⟨sub hx,fun h ↦ disjoint_left.mp sep h hx⟩)
  have one : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have fixedA (s) : f (directedCircle A s) = directedCircle A s :=
    fix _ fun h ↦ h.2 (Or.inl (A.mem_core s))
  have fixedB (s) : f (directedCircle B s) = directedCircle B s :=
    fix _ fun h ↦ h.2 (Or.inr (B.mem_core s))
  refine ⟨SpaceIsotopy.conjugate J K.symm,r,fun t ht x hx ↦ ?_,fun s ↦ ?_⟩
  · change K.backward (1,J.forward (t,f x)) = x
    have out : f x ∉ V := by
      by_cases xs : x ∈ S
      · exact fun h ↦ h.2 ⟨x,xs,rfl⟩
      · have xu : x ∉ U := fun h ↦ hx ⟨h,xs⟩
        rw [show f x = x from fix _ fun h ↦ xu h.1]
        exact fun h ↦ xu h.1
    rw [stationary t ht _ out]
    exact K.left_inv 1 one x
  · change K.backward (1,J.forward (1,f (directedCircle A s))) = _
    rw [fixedA,matchCore]
    exact (congrArg (fun x ↦ K.backward (1,x)) (fixedB (r.angle s)).symm).trans (K.left_inv 1 one _)

end Turaev94.RibbonGraphs.Annulus
