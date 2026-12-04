/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutCharts
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Material coordinates of a transverse cut

In a sufficiently narrow central strip, the visits to the cutting plane at
every material width are precisely the smooth continuations of the core
visits, in the same longitudinal order.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory Filter
open scoped Topology ContDiff

private theorem extend_smooth_germ {g : ℝ → ℝ} {x : ℝ}
    (h : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ g u) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  refine ⟨fun u ↦ b u * g u,contDiff_iff_contDiffAt.mpr (fun u ↦ ?_),?_⟩
  · by_cases hu : u ∈ tsupport (b : ℝ → ℝ)
    · rw [b.tsupport_eq,Metric.mem_closedBall] at hu
      exact b.contDiff.contDiffAt.mul (sub (Metric.mem_ball.mpr (hu.trans_lt (half_lt_self hr))))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hu).mono fun y hy ↦ by simp only [hy,Pi.zero_apply,zero_mul])
  · filter_upwards [b.eventuallyEq_one] with u hu
    rw [show b u = 1 from hu,one_mul]

/-- The regular material visits in one closed parameter interval. -/
abbrev MaterialVisit (h : ℝ × ℝ → ℝ) (z : ℝ) := {t : ℝ // t ∈ Icc 0 1 ∧ h (1/2,t) = z}

private theorem exists_ordered_material_visits {h : ℝ × ℝ → ℝ} {z : ℝ}
    (ch : Continuous h) [Finite (MaterialVisit h z)]
    (inside : ∀ p : MaterialVisit h z, p.val ∈ Ioo 0 1)
    (charts : ∀ p : MaterialVisit h z, ∃ f : ℝ → ℝ, f (1/2) = p.val ∧
      (∀ᶠ u in 𝓝 (1/2 : ℝ), ContDiffAt ℝ ∞ f u ∧ h (u,f u) = z) ∧
      ∀ᶠ q in 𝓝 ((1/2 : ℝ),p.val), h q = z → f q.1 = q.2) :
    ∃ (m : ℕ) (e : Fin m ≃o MaterialVisit h z) (v : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ p, ContDiff ℝ ∞ (v p) ∧ v p (1/2) = (e p).val) ∧
      ∀ u, |u-1/2| ≤ δ → StrictMono (fun p ↦ v p u) ∧
        (∀ p, v p u ∈ Ioo 0 1) ∧ {t ∈ Icc 0 1 | h (u,t) = z} = range (fun p ↦ v p u) := by
  classical
  choose f center reg inv using charts
  choose v smooth germ using fun p ↦ extend_smooth_germ ((reg p).mono fun _ hg ↦ hg.1)
  have atCenter (p) : v p (1/2) = p.val := (germ p).self_of_nhds.trans (center p)
  have roots (p) : ∀ᶠ u in 𝓝 (1/2 : ℝ), v p u ∈ Ioo 0 1 ∧ h (u,v p u) = z := by
    have mem := (smooth p).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (atCenter p ▸ inside p))
    filter_upwards [mem,germ p,reg p] with u hu he hr
    exact ⟨hu,he ▸ hr.2⟩
  have cmp (p q : MaterialVisit h z) : ∀ᶠ u in 𝓝 (1/2 : ℝ), p < q → v p u < v q u := by
    by_cases lt : p < q
    · have hlt : v p (1/2) < v q (1/2) := by rw [atCenter,atCenter]; exact lt
      exact ((smooth p).continuous.continuousAt.eventually_lt (smooth q).continuous.continuousAt hlt).mono
        fun _ hu _ ↦ hu
    · exact Eventually.of_forall fun _ h ↦ (lt h).elim
  have allCmp := eventually_all.mpr fun p ↦ eventually_all.mpr (cmp p)
  have allRoots := eventually_all.mpr roots
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (allCmp.and allRoots)
  let good := {q : ℝ × ℝ | h q = z → ∃ p, v p q.1 = q.2}
  have atCore (q : ℝ × ℝ) (dom : q ∈ unitSquare) (w : q.1 = 1/2) (hz : h q = z) :
      good ∈ 𝓝[unitSquare] q := by
    obtain ⟨u,t⟩ := q
    change u = 1/2 at w
    subst u
    let p : MaterialVisit h z := ⟨t,dom.2,hz⟩
    have agree := continuous_fst.continuousAt (x := ((1/2 : ℝ),t)) |>.preimage_mem_nhds (germ p)
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [inv p,agree] with a ha he
    exact fun height ↦ ⟨p,he.trans (ha height)⟩
  obtain ⟨s,hs,cover⟩ := exists_uniform_substrip_of_nhds continuous_fst ch atCore
  let δ := min (min (r/2) s) (1/2)
  let _ := Fintype.ofFinite (MaterialVisit h z)
  let e := Fintype.orderIsoFinOfCardEq (MaterialVisit h z) rfl
  refine ⟨_,e,v ∘ e,δ,lt_min (lt_min (half_pos hr) hs) (by norm_num),
    fun p ↦ ⟨smooth (e p),atCenter (e p)⟩,?_⟩
  intro u hu
  have huw := abs_le.mp (hu.trans (min_le_right ..))
  have inRange : u ∈ Icc (0:ℝ) 1 := ⟨by linarith only [huw.1],by linarith only [huw.2]⟩
  have lt := small (Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact
    ((hu.trans (min_le_left ..)).trans (min_le_left ..)).trans_lt (half_lt_self hr)))
  refine ⟨fun p q pq ↦ lt.1 (e p) (e q) (e.strictMono pq),fun p ↦ (lt.2 (e p)).1,Set.ext fun t ↦ ⟨?_,?_⟩⟩
  · rintro ⟨ht,height⟩
    obtain ⟨p,htp⟩ := cover (u,t) ⟨inRange,ht⟩ ((hu.trans (min_le_left ..)).trans (min_le_right ..))
      (by simp only [height,sub_self,abs_zero]; exact hs.le) height
    exact ⟨e.symm p,by simpa only [comp_apply,OrderIso.apply_symm_apply] using htp⟩
  · rintro ⟨p,rfl⟩
    exact ⟨Ioo_subset_Icc_self (lt.2 (e p)).1,(lt.2 (e p)).2⟩

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- The complete ordered material cut on a band, uniformly in transverse width.
Both longitudinal bases are excluded from the list of visits. -/
theorem exists_band_material_visits (d : D.SlicedProjection) (i : d.CutIndex) (b : Fin G.surface.bands) :
    let h (q : ℝ × ℝ) := ((G.surface.band b).param q).2.2
    ∃ (m : ℕ) (e : Fin m ≃o MaterialVisit h (d.cutHeight i)) (v : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ p, ContDiff ℝ ∞ (v p) ∧ v p (1/2) = (e p).val) ∧
      ∀ u, |u-1/2| ≤ δ → StrictMono (fun p ↦ v p u) ∧ (∀ p, v p u ∈ Ioo 0 1) ∧
        {t ∈ Icc 0 1 | h (u,t) = d.cutHeight i} = range (fun p ↦ v p u) := by
  intro h
  let core (p : MaterialVisit h (d.cutHeight i)) : d.CutBranch i :=
    ⟨⟨.inl b,p.val,p.property.1⟩,p.property.2⟩
  let _ : Finite (d.CutBranch i) := (d.generic.finite_level _).to_subtype
  let _ := Finite.of_injective core (fun p q eq ↦ Subtype.ext (congrArg (fun x : d.CutBranch i ↦ x.val.2.val) eq))
  apply exists_ordered_material_visits (G.surface.band b).smooth.continuous.snd.snd
  · intro p
    have ne (e : Base) : p.val ≠ e.coordinate := by
      intro eq
      exact d.base_height_ne_cutHeight i b e (p := (G.surface.band b).param (1/2,p.val)) ⟨1/2,by norm_num,
        congrArg (G.surface.band b).param (Prod.ext rfl eq.symm)⟩ p.property.2
    exact ⟨p.property.1.1.lt_of_ne (ne .bottom).symm,p.property.1.2.lt_of_ne (ne .top)⟩
  · intro p
    obtain ⟨g,center,graph,inv⟩ := d.exists_cut_chart i (core p).val (core p).property
    let z := d.cutHeight i
    have cont : Continuous (fun u : ℝ ↦ (u,z)) := continuous_id.prodMk continuous_const
    refine ⟨fun u ↦ g (u,z),center,?_,?_⟩
    · filter_upwards [cont.continuousAt (x := (1/2 : ℝ)) graph] with u hu
      exact ⟨hu.1.comp u (contDiffAt_id.prodMk contDiffAt_const),hu.2⟩
    · filter_upwards [inv] with q hq
      intro hz
      change g (q.1,h q) = q.2 at hq
      exact (congrArg (fun y ↦ g (q.1,y)) hz).symm.trans hq

/-- An angular origin away from the cut can always be chosen, including for
annuli that never meet the cut. -/
theorem exists_annulus_origin_off_cut (d : D.SlicedProjection) (i : d.CutIndex)
    (a : Fin G.surface.annuli) :
    ∃ θ : ℝ, G.surface.heightFunction (.inr a) θ ≠ d.cutHeight i := by
  by_contra! all
  let p : G.surface.CorePoint := ⟨.inr a,0,le_rfl,zero_lt_one⟩
  have hit : (G.surface.location p).2 = d.cutHeight i := all 0
  have minOccurs : (Event.minimum p).Occurs := ⟨trivial,Eventually.of_forall fun t ↦
    (all 0).trans_le (all t).ge⟩
  exact d.not_mem_event_interval_of_mem_cutGap i (d.cutHeight_mem_cutGap i) _ minOccurs ⟨hit.le,hit.ge⟩

/-- All angular visits in a full turn based away from the cut, in material order.
The angular parameter used by the old annulus is `θ + t`. -/
theorem exists_annulus_material_visits (d : D.SlicedProjection) (i : d.CutIndex)
    (a : Fin G.surface.annuli) (θ : ℝ) (off : G.surface.heightFunction (.inr a) θ ≠ d.cutHeight i) :
    let h (q : ℝ × ℝ) := ((G.surface.annulus a).param (θ+q.2,q.1)).2.2
    ∃ (m : ℕ) (e : Fin m ≃o MaterialVisit h (d.cutHeight i)) (v : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ p, ContDiff ℝ ∞ (v p) ∧ v p (1/2) = (e p).val) ∧
      ∀ u, |u-1/2| ≤ δ → StrictMono (fun p ↦ v p u) ∧ (∀ p, v p u ∈ Ioo 0 1) ∧
        {t ∈ Icc 0 1 | h (u,t) = d.cutHeight i} = range (fun p ↦ v p u) := by
  intro h
  let A := G.surface.annulus a
  let z := d.cutHeight i
  let n (p : MaterialVisit h z) := toIcoDiv (zero_lt_one' ℝ) 0 (θ+p.val)
  let angle (p : MaterialVisit h z) := toIcoMod (zero_lt_one' ℝ) 0 (θ+p.val)
  have inside (p : MaterialVisit h z) : p.val ∈ Ioo 0 1 := by
    have eq : (A.param (θ+p.val,1/2)).2.2 = z := p.property.2
    constructor
    · refine p.property.1.1.lt_of_ne (fun he ↦ off ?_)
      rwa [← he,add_zero] at eq
    · refine p.property.1.2.lt_of_ne (fun he ↦ off ?_)
      rw [he] at eq
      exact (congrArg (fun y : Space ↦ y.2.2) (A.periodic (1/2) (by norm_num) θ)).symm.trans eq
  have shift (p : MaterialVisit h z) (u : ℝ) (hu : u ∈ Icc 0 1) (t : ℝ) :
      A.param (θ+t-n p • (1 : ℝ),u) = A.param (θ+t,u) :=
    (A.periodic u hu).sub_zsmul_eq _
  let core (p : MaterialVisit h z) : d.CutBranch i :=
    ⟨⟨.inr a,angle p,toIcoMod_mem_Ico' zero_lt_one _⟩,
      (congrArg (fun y : Space ↦ y.2.2) (shift p (1/2) (by norm_num) p.val)).trans p.property.2⟩
  let _ : Finite (d.CutBranch i) := (d.generic.finite_level _).to_subtype
  have inj : Injective core := by
    intro p q eq
    have same : angle p = angle q := congrArg (fun x : d.CutBranch i ↦ x.val.2.val) eq
    have wrap := (toIcoMod_eq_toIcoMod zero_lt_one (a := θ)).mpr ((toIcoMod_eq_toIcoMod zero_lt_one).mp same)
    have mem (p : MaterialVisit h z) : θ+p.val ∈ Ico θ (θ+1) :=
      ⟨le_add_of_nonneg_right p.property.1.1,add_lt_add_right (inside p).2 _⟩
    rw [(toIcoMod_eq_self _).mpr (mem p),(toIcoMod_eq_self _).mpr (mem q)] at wrap
    exact Subtype.ext (add_left_cancel wrap)
  let _ := Finite.of_injective core inj
  apply exists_ordered_material_visits (h := h) (A.smooth.continuous.snd.snd.comp
    ((continuous_const.add continuous_snd).prodMk continuous_fst)) inside
  intro p
  obtain ⟨g,center,graph,inv⟩ := d.exists_cut_chart i (core p).val (core p).property
  let m := n p • (1 : ℝ)
  let f (u : ℝ) := g (u,z) + m - θ
  have atCenter : g (1/2,z) = θ+p.val-m := center
  have cut : Continuous (fun u : ℝ ↦ (u,z)) := continuous_id.prodMk continuous_const
  have width : ∀ᶠ u : ℝ in 𝓝 (1/2), u ∈ Ioo 0 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨f,by dsimp only [f]; rw [atCenter]; ring,?_,?_⟩
  · filter_upwards [cut.continuousAt (x := (1/2 : ℝ)) graph,width] with u hu hw
    refine ⟨((hu.1.comp u (contDiffAt_id.prodMk contDiffAt_const)).add contDiffAt_const).sub contDiffAt_const,?_⟩
    change (A.param (θ+f u,u)).2.2 = z
    rw [← shift p u (Ioo_subset_Icc_self hw) (f u),
      show θ+f u-n p • (1 : ℝ) = g (u,z) by dsimp [f,m]; ring]
    exact hu.2
  · let translate (q : ℝ × ℝ) := (q.1,θ+q.2-m)
    have ct : Continuous translate := continuous_fst.prodMk ((continuous_const.add continuous_snd).sub continuous_const)
    have near : ∀ᶠ q in 𝓝 ((1/2 : ℝ),p.val), q.1 ∈ Ioo (0:ℝ) 1 :=
      continuous_fst.continuousAt.preimage_mem_nhds width
    filter_upwards [ct.continuousAt (x := ((1/2 : ℝ),p.val)) inv,near] with q hq hw
    intro hz
    change g (q.1,(A.param (θ+q.2-m,q.1)).2.2) = θ+q.2-m at hq
    change (A.param (θ+q.2,q.1)).2.2 = z at hz
    rw [show A.param (θ+q.2-m,q.1) = A.param (θ+q.2,q.1) from shift p _ (Ioo_subset_Icc_self hw) _,hz] at hq
    dsimp only [f]
    linarith

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
