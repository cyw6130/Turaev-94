/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.NarrowedCuts
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Width and height coordinates near an internal cut

On a regular core branch the longitudinal height derivative is nonzero.
Local inversion gives a smooth graph through each branch, including the
annular seam. Compactness makes the width and height windows uniform and
ensures these graphs cover the entire central subribbon at every cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory StandardProjection
open scoped Topology ContDiff

namespace RibbonSurface

/-- The strand parametrization with transverse coordinate first and longitudinal
coordinate second, for both rectangles and annuli. -/
def stripParam (G : RibbonSurface k l) : G.Strand → ℝ × ℝ → Space
  | .inl b => (G.band b).param
  | .inr a => (G.annulus a).param ∘ Prod.swap

theorem contDiff_stripParam (G : RibbonSurface k l) (r : G.Strand) : ContDiff ℝ ∞ (G.stripParam r) := by
  cases r with
  | inl b => exact (G.band b).smooth
  | inr a => exact (G.annulus a).smooth.comp (contDiff_snd.prodMk contDiff_fst)

theorem stripParam_core (G : RibbonSurface k l) (r : G.Strand) (v : ℝ) :
    G.stripParam r (1/2,v) = G.coreCurve r v := by cases r <;> rfl

end RibbonSurface

private theorem exists_inverse_width_height {P : ℝ × ℝ → Space} (sm : ContDiff ℝ ∞ P) (a : ℝ × ℝ)
    (nonzero : deriv (fun t ↦ (P (a.1,t)).2.2) a.2 ≠ 0) :
    let f (q : ℝ × ℝ) := (q.1,(P q).2.2)
    ∃ v : ℝ × ℝ → ℝ, v (f a) = a.2 ∧
      (∀ᶠ q in 𝓝 (f a), ContDiffAt ℝ ∞ v q ∧ (P (q.1,v q)).2.2 = q.2) ∧
      ∀ᶠ q in 𝓝 a, v (f q) = q.2 := by
  dsimp only
  let f (q : ℝ × ℝ) := (q.1,(P q).2.2)
  have sf : ContDiff ℝ ∞ f := contDiff_fst.prodMk sm.snd.snd
  let L := fderiv ℝ f a
  have fstL (x : ℝ × ℝ) : (L x).1 = x.1 := by
    have h := hasFDerivAt_fst.prodMk (sm.snd.snd.differentiable (by decide) a).hasFDerivAt
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ ↦ (A x).1) h.fderiv
  have second : (L (0,1)).2 = deriv (fun t ↦ (P (a.1,t)).2.2) a.2 := by
    have h := (sf.differentiable (by decide) a).hasFDerivAt.comp_hasDerivAt a.2
      ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id a.2))
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a.2 h).deriv.symm
  have ker : L.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x,y⟩ h
    have zero : x = 0 := (fstL (x,y)).symm.trans (congrArg Prod.fst h)
    subst x
    have replace : ((0:ℝ),y) = y • (0,1) := by simp
    change L (0,y) = 0 at h
    rw [replace,map_smul] at h
    have scalar : y * (L (0,1)).2 = 0 := congrArg Prod.snd h
    rw [second] at scalar
    exact Prod.ext rfl ((mul_eq_zero.mp scalar).resolve_right nonzero)
  have onto := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)
  let A := ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr onto)
  have derivA : HasFDerivAt f A.toContinuousLinearMap a := (sf.differentiable (by decide) a).hasFDerivAt
  let e := sf.contDiffAt.toOpenPartialHomeomorph f derivA (by decide)
  have src : a ∈ e.source := sf.contDiffAt.mem_toOpenPartialHomeomorph_source derivA _
  have tgt := e.map_source src
  have reg : ∀ᶠ q in 𝓝 a, (fderiv ℝ f q).IsInvertible :=
    (sf.continuous_fderiv (by decide)).continuousAt.tendsto.eventually
      (show (fderiv ℝ f a).IsInvertible from ⟨A,rfl⟩).eventually_nhds
  have back : Tendsto e.symm (𝓝 (f a)) (𝓝 a) := by
    change Tendsto e.symm (𝓝 (e a)) (𝓝 a)
    simpa only [e.left_inv src] using (e.symm.continuousAt tgt).tendsto
  refine ⟨fun q ↦ (e.symm q).2,congrArg Prod.snd (e.left_inv src),?_,?_⟩
  · filter_upwards [back.eventually reg,e.open_target.mem_nhds tgt] with q inv hq
    obtain ⟨B,hB⟩ := inv
    have dB : HasFDerivAt f B.toContinuousLinearMap (e.symm q) :=
      hB.symm ▸ (sf.differentiable (by decide) _).hasFDerivAt
    have xy : f (e.symm q) = q := e.right_inv hq
    have h₁ := congrArg Prod.fst xy
    have h₂ := congrArg Prod.snd xy
    change (e.symm q).1 = q.1 at h₁
    exact ⟨(e.contDiffAt_symm hq dB sf.contDiffAt).snd,by rw [← h₁]; exact h₂⟩
  · filter_upwards [e.open_source.mem_nhds src] with q hq
    exact congrArg Prod.snd (e.left_inv hq)

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- In a neighborhood of any core at a regular cut, width and physical height
smoothly determine the longitudinal parameter, uniquely on that branch. -/
theorem exists_cut_chart (d : D.SlicedProjection) (i : d.CutIndex)
    (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = d.cutHeight i) :
    let P := G.surface.stripParam p.1
    ∃ v : ℝ × ℝ → ℝ, v (1/2,d.cutHeight i) = p.2.val ∧
      (∀ᶠ q in 𝓝 (1/2,d.cutHeight i), ContDiffAt ℝ ∞ v q ∧ (P (q.1,v q)).2.2 = q.2) ∧
      ∀ᶠ q in 𝓝 (1/2,p.2.val), v (q.1,(P q).2.2) = q.2 := by
  have core : (fun t ↦ (G.surface.stripParam p.1 (1/2,t)).2.2) = G.surface.heightFunction p.1 :=
    funext fun t ↦ congrArg (fun x : Space ↦ x.2.2) (G.surface.stripParam_core p.1 t)
  have tangent := d.generic.regular_of_no_event_at_height
    (d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i)) p hp
  have ne : deriv (fun t ↦ (G.surface.stripParam p.1 (1/2,t)).2.2) p.2.val ≠ 0 := by
    rw [core,G.surface.deriv_heightFunction]
    exact tangent
  have h := exists_inverse_width_height (G.surface.contDiff_stripParam p.1) (1/2,p.2.val) ne
  have z : (G.surface.stripParam p.1 (1/2,p.2.val)).2.2 = d.cutHeight i := by
    rw [G.surface.stripParam_core]; exact hp
  simpa only [z] using h

/-- Core branches indexing a cut, with the angular seam represented once. -/
abbrev CutBranch (d : D.SlicedProjection) (i : d.CutIndex) :=
  {p : G.surface.CorePoint // (G.surface.location p).2 = d.cutHeight i}

/-- Uniform smooth graphs describing the entire horizontal section of each
central subribbon at every internal cut. Both the width and the height can vary. -/
theorem exists_cut_graphs (d : D.SlicedProjection) :
    ∃ (v : (i : d.CutIndex) → d.CutBranch i → ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ i p, v i p (1/2,d.cutHeight i) = p.val.2.val) ∧
      ∀ (i : d.CutIndex) (w z : ℝ), |w-1/2| ≤ δ → |z-d.cutHeight i| ≤ δ →
        (∀ p, ContDiffAt ℝ ∞ (v i p) (w,z)) ∧
        {x : Space | ∃ (r : G.surface.Strand) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧
          G.surface.stripParam r (w,t) = x ∧ x.2.2 = z} =
          range (fun p : d.CutBranch i ↦ G.surface.stripParam p.val.1 (w,v i p (w,z))) := by
  classical
  let P := G.surface.stripParam
  choose v center graph inverse using fun i (p : d.CutBranch i) ↦ d.exists_cut_chart i p.val p.property
  have param (i) (p : d.CutBranch i) : ∀ᶠ q in 𝓝 (1/2,d.cutHeight i),
      ∃ t ∈ Icc (0:ℝ) 1, P p.val.1 (q.1,t) = P p.val.1 (q.1,v i p q) := by
    obtain ⟨⟨j|a,t⟩,hp⟩ := p
    · let p : d.CutBranch i := ⟨⟨.inl j,t⟩,hp⟩
      have interior : t.val ∈ Ioo (0:ℝ) 1 := by
        have ne (e : Base) : t.val ≠ e.coordinate := by
          intro eq
          apply d.base_height_ne_cutHeight i j e (p := (G.surface.band j).param (1/2,t.val)) _ hp
          exact ⟨1/2,by norm_num,congrArg (G.surface.band j).param (Prod.ext rfl eq.symm)⟩
        exact ⟨t.property.1.lt_of_ne (ne .bottom).symm,t.property.2.lt_of_ne (ne .top)⟩
      have reg := ((graph i p).self_of_nhds).1.continuousAt
      have inRange := reg.preimage_mem_nhds (isOpen_Ioo.mem_nhds (center i p ▸ interior))
      filter_upwards [inRange] with q hq
      exact ⟨v i p q,Ioo_subset_Icc_self hq,rfl⟩
    · let p : d.CutBranch i := ⟨⟨.inr a,t⟩,hp⟩
      have width : ∀ᶠ q : ℝ × ℝ in 𝓝 (1/2,d.cutHeight i), q.1 ∈ Ioo (0:ℝ) 1 :=
        continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [width] with q hq
      let u := v i p q
      exact ⟨toIcoMod zero_lt_one 0 u,Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one _),
        ((G.surface.annulus a).periodic q.1 (Ioo_subset_Icc_self hq)).sub_zsmul_eq _⟩
  let branches (i : d.CutIndex) (q : ℝ × ℝ) :=
    fun p : d.CutBranch i ↦ P p.val.1 (q.1,v i p q)
  have good (i : d.CutIndex) (r : G.surface.Strand) (q : ℝ × ℝ) (hq : q ∈ unitSquare)
      (hw : q.1 = 1/2) (hz : (P r q).2.2 = d.cutHeight i) :
      {a | P r a ∈ range (branches i (a.1,(P r a).2.2))} ∈ 𝓝[unitSquare] q := by
    obtain ⟨w,t⟩ := q
    change w = 1/2 at hw
    subst w
    cases r with
    | inl j =>
      let p : d.CutBranch i := ⟨⟨.inl j,t,hq.2⟩,hz⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (inverse i p)] with a ha
      exact ⟨p,congrArg (P (.inl j)) (Prod.ext rfl ha)⟩
    | inr j =>
      rcases hq.2.2.lt_or_eq with ht | ht
      · let p : d.CutBranch i := ⟨⟨.inr j,t,hq.2.1,ht⟩,hz⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (inverse i p)] with a ha
        exact ⟨p,congrArg (P (.inr j)) (Prod.ext rfl ha)⟩
      · change t = 1 at ht
        subst t
        have seam := ((G.surface.annulus j).periodic (1/2) (by norm_num)).eq
        let p : d.CutBranch i := ⟨⟨.inr j,0,le_rfl,zero_lt_one⟩,(congrArg (fun x : Space ↦ x.2.2) seam).symm.trans hz⟩
        let shift (a : ℝ × ℝ) := (a.1,a.2-1)
        have shiftCenter : shift (1/2,1) = ((1/2:ℝ),0) := Prod.ext rfl (sub_self _)
        have cont : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
        have inv := cont.continuousAt (x := (1/2,1)) |>.preimage_mem_nhds (shiftCenter.symm ▸ inverse i p)
        filter_upwards [mem_nhdsWithin_of_mem_nhds inv,self_mem_nhdsWithin] with a ha hdom
        have per : P (.inr j) (shift a) = P (.inr j) a :=
          ((G.surface.annulus j).periodic a.1 hdom.1).sub_eq a.2
        change v i p (a.1,(P (.inr j) (shift a)).2.2) = a.2-1 at ha
        rw [per] at ha
        refine ⟨p,Eq.trans ?_ per⟩
        exact congrArg (P (.inr j)) (Prod.ext rfl ha)
  choose ε hε cover using fun j : d.CutIndex × G.surface.Strand ↦
    exists_uniform_substrip_of_nhds continuous_fst (G.surface.contDiff_stripParam j.2).continuous.snd.snd
      (good j.1 j.2)
  let finiteFiber (i) : Finite (d.CutBranch i) := (d.generic.finite_level (d.cutHeight i)).to_subtype
  let F := (i : d.CutIndex) × d.CutBranch i
  choose radius pos localGraph using fun j : F ↦ Metric.mem_nhds_iff.mp ((graph j.1 j.2).and (param j.1 j.2))
  have uniform {ι : Type} [Finite ι] (f : ι → ℝ) (positive : ∀ j, 0 < f j) :=
    (Set.finite_range f).isCompact.exists_forall_le' continuous_id.continuousOn
      (by rintro _ ⟨j,rfl⟩; exact positive j)
  obtain ⟨a,ha,boundA⟩ := uniform (ι := F) radius pos
  obtain ⟨b,hb,boundB⟩ := uniform (ι := d.CutIndex × G.surface.Strand) ε hε
  refine ⟨v,min (min (a/2) b) (1/2),lt_min (lt_min (half_pos ha) hb) (by norm_num),center,fun i w z hw hz ↦ ?_⟩
  have close (p : d.CutBranch i) : (w,z) ∈ Metric.ball ((1/2:ℝ),d.cutHeight i) (radius ⟨i,p⟩) := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact lt_of_le_of_lt (((max_le hw hz).trans (min_le_left ..)).trans (min_le_left ..))
      ((half_lt_self ha).trans_le (boundA _ (mem_range_self (f := radius) ⟨i,p⟩)))
  refine ⟨fun p ↦ (localGraph ⟨i,p⟩ (close p)).1.1,Set.ext fun x ↦ ⟨?_,?_⟩⟩
  · rintro ⟨r,t,ht,rfl,zh⟩
    have small := ((min_le_left (min (a/2) b) (1/2)).trans (min_le_right ..)).trans (boundB _ (mem_range_self (f := ε) (i,r)))
    have wbound := abs_le.mp (hw.trans (min_le_right ..))
    have win : w ∈ Icc (0:ℝ) 1 := ⟨by linarith only [wbound.1],by linarith only [wbound.2]⟩
    have mem := cover (i,r) (w,t) ⟨win,ht⟩ (hw.trans small) (zh ▸ hz.trans small)
    exact zh ▸ mem
  · rintro ⟨p,rfl⟩
    obtain ⟨⟨_,height⟩,u,hu,same⟩ := localGraph ⟨i,p⟩ (close p)
    exact ⟨p.val.1,u,hu,same,height⟩

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
