/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ParallelWrithe
public import Turaev94.KirbyCalculus.InvarianceProofs.SlicedCoreDiagram
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The crossing count of blackboard parallels

The projected annular chart is locally invertible along its core. A sufficiently
close radial parallel cannot introduce crossings near equal angular parameters.
The remaining mixed crossings continue the self-crossings in the slicing, so
their overpass-first signed sum is exactly the sliced annulus writhe.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonGraphs KirbyCalculus Set Function Real Filter Topology
open scoped ContDiff

namespace RibbonGraphs.Annulus

/-- The circle at a radial level in the chart's positive angular coordinate, in radians. -/
noncomputable def radianCircle (A : Annulus) (r : Icc (0 : ℝ) 1) (t : ℝ) := A.param (t/(2*π),r)

theorem periodic_radianCircle (A : Annulus) (r : Icc (0 : ℝ) 1) :
    Periodic (A.radianCircle r) (2*π) := by
  intro t
  change A.param ((t+2*π)/(2*π),r.val) = _
  rw [add_div,div_self two_pi_pos.ne']
  exact A.periodic _ r.property _

/-- A smooth radial parameter that stays in the closed strip and traverses
a neighborhood of one half at positive speed. -/
noncomputable def radialLevel (d : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨(1 + sin d)/2,by constructor <;> linarith [neg_one_le_sin d,sin_le_one d]⟩

/-- The family of concentric parallels through the middle circle of the chart. -/
noncomputable def radialParallel (A : Annulus) :
    PeriodicParallel (A.radianCircle ⟨1/2,by norm_num⟩) where
  point z := A.radianCircle (radialLevel z.1) z.2
  smooth := A.smooth.comp ((contDiff_snd.div_const _).prodMk
    ((contDiff_const.add (Real.contDiff_sin.comp contDiff_fst)).div_const _))
  periodic d := A.periodic_radianCircle (radialLevel d)
  central t := by simp [radianCircle,radialLevel]

/-- The derivative of the picture of a blackboard chart is invertible. -/
theorem isInvertible_fderiv_picture (A : Annulus) (bb : A.IsBlackboard) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : (fderiv ℝ (picture ∘ A.param) p).IsInvertible := by
  let F := picture ∘ A.param
  let L : Space →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have d := (L.hasFDerivAt.comp p (A.smooth.differentiable (by simp) p).hasFDerivAt).fderiv
  change fderiv ℝ F p = _ at d
  have columns (v : ℝ × ℝ) : fderiv ℝ F p v =
      v.1 • picture (fderiv ℝ A.param p (1,0)) + v.2 • picture (fderiv ℝ A.param p (0,1)) := by
    rw [← show fderiv ℝ F p (1,0) = picture (fderiv ℝ A.param p (1,0)) from DFunLike.congr_fun d _,
      ← show fderiv ℝ F p (0,1) = picture (fderiv ℝ A.param p (0,1)) from DFunLike.congr_fun d _,
      ← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  exact isInvertible_of_pictureArea_ne_zero columns (bb p hp).ne'

/-- The picture map is injective on a parameter neighborhood of each point
of a blackboard annulus, including points of its boundary. -/
theorem exists_injective_picture (A : Annulus) (bb : A.IsBlackboard) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) :
    ∃ U ∈ 𝓝 p, InjOn (picture ∘ A.param) U := by
  let F := picture ∘ A.param
  have smooth : ContDiff ℝ ∞ F := (contDiff_fst.prodMk contDiff_snd.snd).comp A.smooth
  obtain ⟨e,he⟩ := A.isInvertible_fderiv_picture bb hp
  have h := smooth.contDiffAt (x := p) |>.hasStrictFDerivAt_fderiv (by simp)
  rw [← he] at h
  let e' := h.toOpenPartialHomeomorph F
  exact ⟨e'.source,e'.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,e'.injOn⟩

private theorem chart_near_diagonal (A : Annulus) (bb : A.IsBlackboard) (t : ℝ)
    (ht : t ∈ Icc 0 (2*π)) :
    ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0,t,t),
      picture (A.radianCircle ⟨1/2,by norm_num⟩ z.2.1) =
        picture (A.radialParallel.point (z.1,z.2.2)) →
        z.2.1 = z.2.2 ∧ (radialLevel z.1).val = 1/2 := by
  let p : ℝ × ℝ := (t/(2*π),1/2)
  have hp : p ∈ unitSquare := ⟨⟨div_nonneg ht.1 two_pi_pos.le,(div_le_one two_pi_pos).mpr ht.2⟩,by norm_num⟩
  obtain ⟨U,hU,inj⟩ := A.exists_injective_picture bb hp
  let left (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ := (z.2.1/(2*π),1/2)
  let right (z : ℝ × (ℝ × ℝ)) := (z.2.2/(2*π),(radialLevel z.1).val)
  have hl : Continuous left := (continuous_snd.fst.div_const _).prodMk continuous_const
  have hr : Continuous right := (continuous_snd.snd.div_const _).prodMk
    ((continuous_const.add (Real.continuous_sin.comp continuous_fst)).div_const _)
  have eq : right (0,t,t) = p := by simp [right,p,radialLevel]
  have lim : Tendsto right (𝓝 (0,t,t)) (𝓝 p) := eq ▸ hr.tendsto _
  filter_upwards [hl.tendsto (0,t,t) hU,lim hU] with z h₁ h₂ he
  have equal : left z = right z := inj h₁ h₂ he
  exact ⟨(div_left_inj' two_pi_pos.ne').mp (congrArg Prod.fst equal),(congrArg Prod.snd equal).symm⟩

private theorem eventually_no_diagonal (A : Annulus) (bb : A.IsBlackboard) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∀ a : Real.Angle,
      (a,a) ∉ A.radialParallel.overcrossings (A.periodic_radianCircle _) d := by
  let K := Icc (0 : ℝ) (2*π)
  have no : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ t ∈ K,
      ¬ (picture (A.radianCircle ⟨1/2,by norm_num⟩ t) = picture (A.radialParallel.point (d,t)) ∧
        (A.radianCircle ⟨1/2,by norm_num⟩ t).2.1 < (A.radialParallel.point (d,t)).2.1) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    let f (z : ℝ × ℝ) := (z.1,z.2,z.2)
    have cont : Continuous f := continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
    filter_upwards [(cont.tendsto (0,t)) (A.chart_near_diagonal bb t ht)] with z hz he
    have eq := (hz he.1).2
    change (radialLevel z.1).val = 1/2 at eq
    have lt := he.2
    change (A.param (z.2/(2*π),1/2)).2.1 < (A.param (z.2/(2*π),(radialLevel z.1).val)).2.1 at lt
    rw [eq] at lt
    exact lt_irrefl _ lt
  filter_upwards [no] with d hd a
  let : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  let t := AddCircle.equivIco (2*π) 0 a
  have ang : ((t.val : ℝ) : Real.Angle) = a := AddCircle.coe_equivIco
  rw [← ang]
  exact hd t.val (Ico_subset_Icc_self (by simpa [K] using t.property))

end RibbonGraphs.Annulus

namespace KirbyCalculus

private theorem parallel_congr {f g : ℝ → Space} {P : PeriodicParallel f} {Q : PeriodicParallel g}
    (pf : Periodic f (2*π)) (pg : Periodic g (2*π)) (same : f = g) (points : P.point = Q.point) :
    P.overcrossings pf = Q.overcrossings pg ∧ P.crossingArea pf = Q.crossingArea pg ∧
    P.crossingSign pf = Q.crossingSign pg := by
  subst g
  cases P
  cases Q
  cases points
  exact ⟨rfl,rfl,rfl⟩

/-- For every completely sliced blackboard annulus, the sufficiently close
radial parallels have finite transverse mixed overcrossings with signed sum
equal to the writhe measured by the slicing. -/
theorem eventually_parallel_crossing_sum_annulusWrithe {C : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] {G : ColoredRibbonSurface C [] []}
    {D : StandardProjection G} (d : D.SlicedProjection) (a : Fin G.surface.annuli) :
    let A := G.surface.annulus a
    let p := A.periodic_radianCircle ⟨1/2,by norm_num⟩
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ S : Finset (Real.Angle × Real.Angle),
      (∀ x, x ∈ S ↔ x ∈ A.radialParallel.overcrossings p r) ∧
      (∀ x ∈ S, A.radialParallel.crossingArea p r x ≠ 0) ∧
      ∑ x ∈ S, A.radialParallel.crossingSign p r x = annulusWrithe d a := by
  let A := G.surface.annulus a
  obtain ⟨L,core,wr,_⟩ := exists_linkDiagram_of_sliced_annulus d a
  have c : A.radianCircle ⟨1/2,by norm_num⟩ = L.curve 0 := by
    funext t
    change A.param (t/(2*π),1/2) = _
    rw [core]
    congr 1
    field_simp
  let P : PeriodicParallel (L.curve 0) := {
    point := A.radialParallel.point
    smooth := A.radialParallel.smooth
    periodic := A.radialParallel.periodic
    central t := (A.radialParallel.central t).trans (congrFun c t) }
  have chart (t : ℝ) (ht : t ∈ Ico 0 (2*π)) :
      ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0,t,t),
        picture (L.curve 0 z.2.1) = picture (P.point (z.1,z.2.2)) → z.2.1 = z.2.2 := by
    filter_upwards [A.chart_near_diagonal (D.annulus_blackboard a) t (Ico_subset_Icc_self ht)] with z h he
    exact (h ((congrArg picture (congrFun c _)).trans he)).1
  have off := L.eventually_parallel_offDiagonal_sum 0 P chart
  obtain ⟨om,area,sgn⟩ := parallel_congr (P := P) (Q := A.radialParallel) (L.periodic_curve 0)
    (A.periodic_radianCircle _) c.symm rfl
  rw [om,area,sgn] at off
  filter_upwards [off,A.eventually_no_diagonal (D.annulus_blackboard a)] with r off nd
  obtain ⟨S,mem,reg,sum⟩ := off
  refine ⟨S,fun x ↦ ?_,reg,sum.trans wr⟩
  rw [mem]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx,?_⟩
    rintro he
    have eq : (x.1,x.1) = x := Prod.ext rfl he
    apply nd x.1
    rwa [eq]

end KirbyCalculus
end Turaev94
