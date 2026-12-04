/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.LocalShear
public import Turaev94.RibbonGraphs.StandardPosition.CurlSites
public import Turaev94.RibbonGraphs.StandardPosition.DisjointMotions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Simultaneous straightening of isolated regular core germs

A regular height has a smooth local inverse. A horizontal shear subtracts the
two horizontal coordinates as functions of height. Its compact localization
straightens the curve near one point and preserves height everywhere.

Straighten one height-regular germ on each strand. The supports miss the
critical locus, each coupon column, and both boundary planes. The new picture
is still immersed and the marked points retain their unique spatial lifts.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter
open scoped ContDiff Topology

private theorem exists_smooth_height_inverse {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {u : ℝ}
    (reg : deriv f u ≠ 0) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ t in 𝓝 u, g (f t) = t := by
  have d := (sf.hasStrictDerivAt (x := u) (by decide)).hasStrictFDerivAt_equiv reg
  let e := d.toOpenPartialHomeomorph f
  have hn := d.image_mem_toOpenPartialHomeomorph_target
  have back : e.symm (f u) = u := e.left_inv d.mem_toOpenPartialHomeomorph_source
  let V := {x | deriv f (e.symm x) ≠ 0}
  have nb : e.target ∩ V ∈ 𝓝 (f u) := inter_mem (e.open_target.mem_nhds hn)
    ((e.continuousAt_symm hn).preimage_mem_nhds ((isOpen_ne_fun (contDiff_infty_iff_deriv.mp sf).2.continuous
      continuous_const).mem_nhds (back.symm ▸ reg)))
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp nb
  obtain ⟨β,sβ,_,supp,one⟩ := exists_smooth_plateau (isCompact_singleton (x := f u)) op
    (singleton_subset_iff.mpr mem)
  let g x := β x * e.symm x
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x ↦ ?_),?_⟩
  · by_cases hx : x ∈ tsupport β
    · have h := sub (supp hx)
      exact sβ.contDiffAt.mul (e.contDiffAt_symm h.1
        (((sf.differentiable (by decide) _).hasDerivAt).hasFDerivAt_equiv h.2) sf.contDiffAt)
    · apply contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [g,image_eq_zero_of_notMem_tsupport hy]
  · filter_upwards [(one _ (mem_singleton _)).comp_tendsto (sf.continuous.tendsto u),e.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source] with t ht hb
    change β (f t) = 1 at ht
    simp only [g,ht,one_mul]
    exact e.left_inv hb

/-- Straighten a height-regular curve germ by a compactly supported
height-preserving ambient isotopy in any prescribed open neighborhood. -/
theorem AmbientIsotopy.exists_vertical_germ {f : ℝ → Space} (sf : ContDiff ℝ ∞ f) {u : ℝ}
    (reg : deriv (fun t ↦ (f t).2.2) u ≠ 0) {U : Set Space} (op : IsOpen U)
    (inside : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1) (mem : f u ∈ U) :
    ∃ (I : AmbientIsotopy) (K : Set Space), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, I.endpoint x = x) ∧ (∀ x : Space, (I.endpoint x).2.2 = x.2.2) ∧
      ∀ᶠ t in 𝓝 u, I.endpoint (f t) = ((f u).1,(f u).2.1,(f t).2.2) := by
  obtain ⟨g,sg,left⟩ := exists_smooth_height_inverse sf.snd.snd reg
  let v (x : Space) : Space := ((f u).1-(f (g x.2.2)).1,(f u).2.1-(f (g x.2.2)).2.1,0)
  have s := (sf.comp sg).comp (show ContDiff ℝ ∞ (fun x : Space ↦ x.2.2) from contDiff_snd.snd)
  have sm : ContDiff ℝ ∞ v := (contDiff_const.sub s.fst).prodMk ((contDiff_const.sub s.snd.fst).prodMk contDiff_const)
  have line (a : ℝ) (x) : v (x + a • v x) = v x := by simp [v]
  have zero : v (f u) = 0 := by simp [v,left.self_of_nhds]
  obtain ⟨I,K,cp,sub,fix,along,germ⟩ := exists_localized_shear v sm line
    (isCompact_singleton (x := f u)) op inside (by
      intro a _ x hx
      rw [mem_singleton_iff.mp hx,zero,smul_zero,add_zero]; exact mem)
  refine ⟨I,K,cp,sub,fix,fun x ↦ ?_,?_⟩
  · obtain ⟨a,ha⟩ := along x
    simp [ha,v]
  · filter_upwards [(germ _ (mem_singleton _)).comp_tendsto (sf.continuous.tendsto u),left] with t ht hb
    change I.endpoint (f t) = f t + v (f t) at ht
    rw [ht]
    change g (f t).2.2 = t at hb
    ext <;> simp [v,hb]

end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

/-- Distinct marked points in an open set have pairwise disjoint open
neighborhoods contained in it. -/
theorem exists_disjoint_site_opens {ι : Type*} [Finite ι] (c : ι → Space) (inj : Injective c)
    {V : Set Space} (op : IsOpen V) (mem : ∀ i, c i ∈ V) :
    ∃ U : ι → Set Space, (∀ i, IsOpen (U i) ∧ c i ∈ U i ∧ U i ⊆ V) ∧
      Pairwise fun i j ↦ Disjoint (U i) (U j) := by
  let U i := V ∩ ⋂ j : {j // j ≠ i}, {x : Space | dist x (c i) < dist x (c j.val)}
  refine ⟨U,fun i ↦ ⟨op.inter (isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)),?_,inter_subset_left⟩,?_⟩
  · exact ⟨mem i,mem_iInter.mpr fun j ↦ by simpa using dist_pos.mpr (inj.ne j.property.symm)⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    exact lt_asymm (show dist x (c i) < dist x (c j) from mem_iInter.mp hi.2 ⟨j,ne.symm⟩)
      (mem_iInter.mp hj.2 ⟨i,ne⟩)

/-- Straighten disjoint regular germs on all strands, preserving immersion and
clean flat coupons. Each marked point has a unique lift on the closed charts. -/
theorem exists_vertical_sites (F : Fin G.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.coupon i))
    (black : ∀ i, (G.coupon i).IsBlackboard)
    (contacts : ∀ p q, G.location p ∈ (F q).rectangle ↔ G.AttachedAt p q)
    (reg : ∀ p, G.tangent p ≠ 0) (crit : {p : G.CorePoint | (G.tangent p).2 = 0}.Finite)
    (trans : ∀ p q, G.Overcrossing p q → pictureArea (G.tangent p) (G.tangent q) ≠ 0) :
    ∃ (J : AmbientIsotopy) (hj : J.FixesCollars), let P := G.moved J hj
      (∀ i, (F i).Realizes (P.coupon i) ∧ (P.coupon i).IsBlackboard) ∧
      (∀ p q, P.location p ∈ (F q).rectangle ↔ P.AttachedAt p q) ∧
      (∀ p, P.tangent p ≠ 0) ∧ ∃ u : P.Strand → ℝ, ∀ i, let c := P.coreCurve i (u i)
        u i ∈ Ioo (0 : ℝ) 1 ∧ c.2.2 ∈ Ioo (0 : ℝ) 1 ∧
        (∀ q, picture c ∉ (F q).rectangle) ∧ deriv (P.heightFunction i) (u i) ≠ 0 ∧
        (∀ᶠ t in 𝓝 (u i), P.coreCurve i t = (c.1,c.2.1,P.heightFunction i t)) ∧
        ∀ j t, t ∈ Icc (0 : ℝ) 1 → P.coreCurve j t = c → j = i ∧ t = u i := by
  classical
  choose u inner dz avoid uniq using G.exists_regular_curl_site F contacts crit trans
  let c i := G.coreCurve i (u i)
  have dom i : u i ∈ G.coreDomain i := by cases i <;> exact ⟨(inner _).1.le,by first | exact (inner _).2 | exact (inner _).2.le⟩
  let p (i) : G.CorePoint := ⟨i,u i,dom i⟩
  have z i : (c i).2.2 ∈ Ioo (0 : ℝ) 1 := G.core_height_interior (p := p i) (by cases i <;> first | exact inner _ | trivial)
  have nz i : deriv (G.heightFunction i) (u i) ≠ 0 := (G.deriv_heightFunction (p i)).symm ▸ dz i
  let B := (fun v : G.CorePoint ↦ G.coreCurve v.1 v.2.val) '' {v | (G.tangent v).2 = 0}
  let V := {x : Space | x.2.2 ∈ Ioo (0 : ℝ) 1} ∩ (⋂ q, {x : Space | picture x ∉ (F q).rectangle}) ∩ Bᶜ
  have op : IsOpen V := ((isOpen_Ioo.preimage continuous_snd.snd).inter (isOpen_iInter_of_finite fun _ ↦
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl.preimage (continuous_fst.prodMk continuous_snd.snd))).inter
      (crit.image _).isClosed.isOpen_compl
  have mem i : c i ∈ V := by
    refine ⟨⟨z i,mem_iInter.mpr (avoid i)⟩,?_⟩
    rintro ⟨v,hv,eq⟩
    have same : v = p i := G.injective_corePoint eq
    subst v
    exact dz i hv
  have inj : Injective c := fun {i j} eq ↦ (uniq j i (u i) ⟨(inner i).1.le,(inner i).2.le⟩ (congrArg picture eq)).1
  obtain ⟨U,hood,dis⟩ := exists_disjoint_site_opens c inj op mem
  choose I K cp sub off ht vert using fun i ↦ AmbientIsotopy.exists_vertical_germ (G.contDiff_coreCurve i)
    (nz i) (hood i).1 (fun _ h ↦ ((hood i).2.2 h).1.1) (hood i).2.1
  obtain ⟨J,agree,fix⟩ := AmbientIsotopy.exists_disjoint_composite I K U sub (fun i ↦ (hood i).1)
    (fun i _ h ↦ let hz := ((hood i).2.2 h).1.1; ⟨hz.1.le,hz.2.le⟩) dis off
  let A := ⋃ i, K i
  have cpA : IsCompact A := isCompact_iUnion cp
  have safe {x} (hx : x ∈ A) : x ∈ V := by obtain ⟨i,h⟩ := mem_iUnion.mp hx; exact (hood i).2.2 (sub i h)
  obtain ⟨hj,forms,hit⟩ := G.moved_frames_of_support F flat black contacts J cpA
    (fun _ h ↦ ⟨(safe h).1.1,mem_iInter.mp (safe h).1.2⟩) fix
  let P := G.moved J hj
  have height (x : Space) : (J.endpoint x).2.2 = x.2.2 := by
    by_cases h : x ∈ A
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [(agree i x (sub i hi)).self_of_nhds,ht i]
    · rw [fix x h]
  have he (i : G.Strand) : P.heightFunction i = G.heightFunction i := by
    funext t
    change ((P.coreCurve i t).2.2) = _
    rw [G.moved_coreCurve]
    exact height _
  have mv (i : G.Strand) (t : ℝ) : P.coreCurve i t = J.endpoint (G.coreCurve i t) := congrFun (G.moved_coreCurve J hj i) t
  have arc (i : G.Strand) : ∀ᶠ t in 𝓝 (u i), P.coreCurve i t = ((c i).1,(c i).2.1,P.heightFunction i t) := by
    filter_upwards [(agree i _ (hood i).2.1).comp_tendsto ((G.contDiff_coreCurve i).continuous.tendsto _),vert i] with t ha hb
    rw [mv i t,he i]
    exact ha.trans hb
  have center (i : G.Strand) : P.coreCurve i (u i) = c i := (arc i).self_of_nhds.trans (by rw [he i]; rfl)
  refine ⟨J,hj,forms,hit,?_,u,fun i ↦ ?_⟩
  · intro w zero
    let e := G.movedCorePoints J hj
    obtain ⟨v,rfl⟩ := e.surjective w
    have arg : (e v).2.val = v.2.val := by cases v with | mk i t => cases i <;> rfl
    have idx : (e v).1 = v.1 := by cases v with | mk i t => cases i <;> rfl
    have hz := P.deriv_heightFunction (e v)
    rw [arg] at hz
    erw [idx,he v.1,G.deriv_heightFunction v] at hz
    have old : (G.tangent v).2 = 0 := hz.trans (congrArg Prod.snd zero)
    have out : G.coreCurve v.1 v.2.val ∉ A := fun h ↦ (safe h).2 ⟨v,old,rfl⟩
    have germ : J.endpoint =ᶠ[𝓝 (G.coreCurve v.1 v.2.val)] id :=
      Filter.mem_of_superset (cpA.isClosed.isOpen_compl.mem_nhds out) fun x hx ↦ fix x hx
    have eq : P.projectedCore v.1 =ᶠ[𝓝 v.2.val] G.projectedCore v.1 := by
      filter_upwards [germ.comp_tendsto ((G.contDiff_coreCurve v.1).continuous.tendsto _)] with t hh
      change picture (P.coreCurve v.1 t) = _
      rw [mv v.1 t]
      exact congrArg picture hh
    apply reg v
    change deriv (P.projectedCore (e v).1) (e v).2.val = 0 at zero
    rw [arg] at zero
    erw [idx,eq.deriv_eq] at zero
    exact zero
  · dsimp only
    erw [center i]
    refine ⟨inner i,z i,avoid i,he i ▸ nz i,arc i,?_⟩
    intro j t h eq
    have hs (m : G.Strand) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : G.coreCurve m r ∈ slab := by
      let ok := G.admissibleParameter_of_mem_Icc m hr
      rw [← G.coreCurve_corePointAt m r ok]
      exact G.in_slab _ (G.core_mem_support (G.corePointAt m r ok))
    have ee := (mv j t).symm.trans (eq.trans ((center i).symm.trans (mv i (u i))))
    exact uniq i j t h (congrArg picture (J.leftInvOn_endpoint.injOn (hs j t h) (hs i _ ⟨(inner i).1.le,(inner i).2.le⟩) ee))

end Turaev94.RibbonGraphs.RibbonSurface
