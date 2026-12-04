/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.FramingLinkingNumber

/-!
# Displacing a blackboard annulus in the viewing direction

Any sufficiently small nonzero depth translation separates the entire annulus
from itself. At a given spatial point this follows from the picture chart.
Compactness gives a uniform translation interval, including at the angular seam.
On two charts of the same support this allows each core to move to a common
boundary while the other loop stays on the displaced sheet.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open KirbyCalculus Set Function Filter Topology Real
open scoped ContDiff

private abbrev Plane := ℝ × ℝ
private abbrev Level := Icc (0 : ℝ) 1

/-- Equal chart points in the square differ by an integer angular shift. -/
theorem exists_angular_shift_of_param_eq (A : Annulus) {u v : ℝ × ℝ} (hu : u ∈ unitSquare)
    (hv : v ∈ unitSquare) (eq : A.param v = A.param u) :
    ∃ k : ℤ, (v.1+k • (1 : ℝ),v.2) = u := by
  let red (z : Plane) := (toIcoMod zero_lt_one 0 z.1,z.2)
  have mem (z : Plane) (hz : z ∈ unitSquare) : red z ∈ Ico (0 : ℝ) 1 ×ˢ Icc 0 1 :=
    ⟨toIcoMod_mem_Ico' _ _,hz.2⟩
  have val (z : Plane) (hz : z ∈ unitSquare) : A.param (red z) = A.param z :=
    (A.periodic z.2 hz.2).sub_zsmul_eq _
  have h := A.embedding (mem v hv) (mem u hu) ((val v hv).trans (eq.trans (val u hu).symm))
  obtain ⟨k,hk⟩ := (toIcoMod_eq_toIcoMod zero_lt_one (a := (0 : ℝ)) (b := v.1) (c := u.1)).mp
    (congrArg Prod.fst h)
  have hs := congrArg (fun p : Plane ↦ p.2) h
  exact ⟨k,Prod.ext (by linarith only [hk]) hs⟩

/-- Every sufficiently small nonzero translation in ambient depth moves the
entire blackboard annulus off its original support. -/
theorem exists_disjoint_depth_translates (A : Annulus) (bb : A.IsBlackboard) :
    ∃ δ > (0 : ℝ), ∀ d, 0 < |d| → |d| < δ →
      Disjoint ((fun p ↦ p + (0,d,0)) '' A.support) A.support := by
  let K := unitSquare ×ˢ unitSquare
  let c (z : ℝ × (Plane × Plane)) := A.param z.2.1 + (0,z.1,0)
  let b (z : ℝ × (Plane × Plane)) := A.param z.2.2
  have hc : Continuous c := (A.smooth.continuous.comp continuous_snd.fst).add
    (continuous_const.prodMk (continuous_fst.prodMk continuous_const))
  have hb : Continuous b := A.smooth.continuous.comp continuous_snd.snd
  have stable : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z ∈ K, z ∈ K → c (d,z) = b (d,z) → d = 0 := by
    apply ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    by_cases h : A.param v = A.param u
    · obtain ⟨k,sk⟩ := A.exists_angular_shift_of_param_eq hu hv h
      let shift (x : Plane) := (x.1+k • (1 : ℝ),x.2)
      obtain ⟨U,hU,inj⟩ := A.exists_injective_picture bb hu
      have l : Tendsto (fun z : ℝ × (Plane × Plane) ↦ z.2.1) (𝓝 (0,u,v)) (𝓝 u) :=
        continuous_snd.fst.tendsto _
      have hr : Continuous (fun z : ℝ × (Plane × Plane) ↦ shift z.2.2) := by unfold shift; fun_prop
      have right : Tendsto (fun z : ℝ × (Plane × Plane) ↦ shift z.2.2) (𝓝 (0,u,v)) (𝓝 u) :=
        by
          rw [← show shift v = u from sk]
          exact hr.tendsto _
      filter_upwards [l hU,right hU] with z h₁ h₂ hz he
      have atV : A.param (shift z.2.2) = A.param z.2.2 := (A.periodic _ hz.2.2).zsmul k _
      have shadow : picture (A.param z.2.1) = picture (A.param (shift z.2.2)) := by
        rw [atV]
        exact Prod.ext (by simpa [c,b,picture] using congrArg Prod.fst he)
          (by simpa [c,b,picture] using congrArg (fun p : Space ↦ p.2.2) he)
      have equal := (congrArg A.param (inj h₁ h₂ shadow)).trans atV
      have y := congrArg (fun p : Space ↦ p.2.1) he
      change (A.param z.2.1).2.1 + z.1 = (A.param z.2.2).2.1 at y
      rwa [equal,add_eq_left] at y
    · have neq : c (0,u,v) ≠ b (0,u,v) := by simpa [b,c,show ((0,0,0) : Space) = 0 from rfl] using Ne.symm h
      filter_upwards [(isOpen_ne_fun hc hb).mem_nhds neq] with z h _ e
      exact (h e).elim
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp stable
  refine ⟨δ,hδ,fun d hn hd ↦ disjoint_left.mpr ?_⟩
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ ⟨v,hv,he⟩
  have hd' : d ∈ Metric.ball (0 : ℝ) δ := by simpa [Real.dist_eq] using hd
  exact (abs_pos.mp hn) (sub hd' (u,v) ⟨hu,hv⟩ ⟨hu,hv⟩ he.symm)

/-- Add a constant depth displacement to a parametrized curve. -/
def _root_.Turaev94.KirbyCalculus.PeriodicSpaceCurve.translateDepth (c : PeriodicSpaceCurve) (d : ℝ) :
    PeriodicSpaceCurve where
  point s := c.point s + (0,d,0)
  smooth := c.smooth.add contDiff_const
  periodic s := congrArg (· + (0,d,0)) (c.periodic s)

theorem range_parallelCurve_subset (A : Annulus) (r : Icc (0 : ℝ) 1) :
    range (A.parallelCurve r).point ⊆ A.support := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,he⟩ := (A.periodic r r.property).exists_mem_Ico₀ zero_lt_one t
  exact ⟨(u,r.val),⟨Ico_subset_Icc_self hu,r.property⟩,he.symm⟩

private theorem depthHomotopy (A : Annulus) (r s : Level) (ne : r ≠ s)
    {δ : ℝ} (pos : 0 < δ) (h : ∀ d, 0 < d → d ≤ δ →
      Disjoint ((fun p ↦ p + (0,d,0)) '' A.support) A.support) :
    PeriodicSpaceCurve.LinkHomotopic (A.parallelCurve r) (A.parallelCurve s)
      ((A.parallelCurve r).translateDepth δ) (A.parallelCurve s) := by
  let f := A.parallelCurve r
  let g := A.parallelCurve s
  let F : f.Homotopy (f.translateDepth δ) := {
    point z := f.point z.2 + (0,z.1*δ,0)
    smooth := (f.smooth.comp contDiff_snd).add
      (contDiff_const.prodMk ((contDiff_fst.mul contDiff_const).prodMk contDiff_const))
    periodic t u := congrArg (· + (0,t*δ,0)) (f.periodic u)
    start u := by simp
    finish u := by simp [PeriodicSpaceCurve.translateDepth] }
  refine ⟨F,PeriodicSpaceCurve.Homotopy.refl g,fun t ht ↦ ?_⟩
  by_cases ht₀ : t = 0
  · subst t
    change Disjoint (range fun u ↦ f.point u + (0,0*δ,0)) (range g.point)
    simp only [zero_mul,show ((0,0,0) : Space) = 0 from rfl,add_zero]
    exact disjoint_parallelCurve (A := A) ne
  · have off := h (t*δ) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht₀)) pos) (mul_le_of_le_one_left pos.le ht.2)
    apply off.mono _ (A.range_parallelCurve_subset s)
    rintro _ ⟨u,rfl⟩
    exact mem_image_of_mem _ (A.range_parallelCurve_subset r (mem_range_self u))

/-- Move parallel circles to the same angular parametrization on any chosen
radial level, keeping the first circle displaced from the annulus in depth.
The displacement works simultaneously for every chart of the given support. -/
theorem linkHomotopic_displaced_level (A : Annulus) (r s e : Icc (0 : ℝ) 1) (ne : r ≠ s)
    {δ : ℝ} (pos : 0 < δ) (off : ∀ d, 0 < d → d ≤ δ →
      Disjoint ((fun p ↦ p + (0,d,0)) '' A.support) A.support) :
    PeriodicSpaceCurve.LinkHomotopic (A.parallelCurve r) (A.parallelCurve s)
      ((A.parallelCurve e).translateDepth δ) (A.parallelCurve e) := by
  apply (A.depthHomotopy r s ne pos off).trans
  let level (v : Level) (t : ℝ) := (1-smoothTransition t)*v.val + smoothTransition t*e.val
  have bound (v : Level) (t) : level v t ∈ Icc (0 : ℝ) 1 := by
    have lo := smoothTransition.nonneg t
    have hi := sub_nonneg.mpr (smoothTransition.le_one t)
    refine ⟨add_nonneg (mul_nonneg hi v.property.1) (mul_nonneg lo e.property.1),?_⟩
    calc
      _ ≤ (1-smoothTransition t)*1 + smoothTransition t*1 :=
        add_le_add (mul_le_mul_of_nonneg_left v.property.2 hi) (mul_le_mul_of_nonneg_left e.property.2 lo)
      _ = 1 := by ring
  let H (v : Level) (d : ℝ) : ((A.parallelCurve v).translateDepth d).Homotopy
      ((A.parallelCurve e).translateDepth d) := {
    point z := A.param (z.2,level v z.1) + (0,d,0)
    smooth := (A.smooth.comp (contDiff_snd.prodMk (by unfold level; fun_prop))).add contDiff_const
    periodic t u := congrArg (· + (0,d,0)) (A.periodic _ (bound v t) u)
    start u := by simp [level,PeriodicSpaceCurve.translateDepth,parallelCurve]
    finish u := by simp [level,PeriodicSpaceCurve.translateDepth,parallelCurve] }
  let H₀ : (A.parallelCurve s).Homotopy (A.parallelCurve e) := {
    point z := A.param (z.2,level s z.1)
    smooth := A.smooth.comp (contDiff_snd.prodMk (by unfold level; fun_prop))
    periodic t := A.periodic _ (bound s t)
    start u := by simp [level,parallelCurve]
    finish u := by simp [level,parallelCurve] }
  refine ⟨H r δ,H₀,fun t _ ↦ (off δ pos le_rfl).mono ?_ ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact mem_image_of_mem _ (A.range_parallelCurve_subset ⟨_,bound r t⟩ (mem_range_self u))
  · rintro _ ⟨u,rfl⟩
    exact A.range_parallelCurve_subset ⟨_,bound s t⟩ (mem_range_self u)

end Turaev94.RibbonGraphs.Annulus
