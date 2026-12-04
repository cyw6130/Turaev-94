/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ThinStripFamilies

/-!
# Straightening the radial coordinate of an embedded ribbon

Shrink the entire annulus and then interpolate to its radial derivative along
the middle circle. The charts of the interpolation have the same first
derivative there, so a common positive width works for every intermediate time.
The ambient motion can be supported in any neighborhood of the original annulus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open KirbyCalculus Real Set Function Topology Filter
open scoped ContDiff

private abbrev Plane := ℝ × ℝ
private abbrev Level := Icc (0 : ℝ) 1

/-- The first radial derivative of the ribbon chart at its middle circle. -/
noncomputable def radialVector (A : Annulus) (s : ℝ) : Space :=
  fderiv ℝ A.param (s,1/2) (0,1)

theorem contDiff_radialVector (A : Annulus) : ContDiff ℝ ∞ A.radialVector :=
  ((A.smooth.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

theorem periodic_radialVector (A : Annulus) : Periodic A.radialVector 1 := by
  intro s
  let d (s : ℝ) := deriv (fun y : ℝ ↦ A.param (s,y)) (1/2)
  have eq (s : ℝ) : d s = A.radialVector s :=
    ((A.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const (1/2) s).prodMk (hasDerivAt_id (1/2)))).deriv
  rw [← eq,← eq]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)] with y hy
  exact A.periodic _ ⟨hy.1.le,hy.2.le⟩ s

private noncomputable def thinChart (w : ℝ) (p : Plane) : Plane := (p.1,1/2+w*(p.2-1/2))

private theorem thinChart_mem {w : ℝ} (hw : w ∈ Icc 0 1) {p : Plane} (hp : p ∈ unitSquare) :
    thinChart w p ∈ unitSquare := by
  refine ⟨hp.1,?_,?_⟩ <;> dsimp [thinChart] <;> nlinarith [mul_nonneg hw.1 hp.2.1,
    mul_nonneg hw.1 (sub_nonneg.mpr hp.2.2),hw.2]

private noncomputable def narrow (A : Annulus) (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) : Annulus where
  param := A.param ∘ thinChart w
  smooth := A.smooth.comp (by unfold thinChart; fun_prop)
  immersion p hp := by
    let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have h : HasFDerivAt (thinChart w) L p := hasFDerivAt_fst.prodMk
      ((((hasFDerivAt_snd).sub_const _).const_smul w).const_add _)
    rw [fderiv_comp p (A.smooth.differentiable (by simp) _) h.differentiableAt,h.fderiv]
    apply (A.immersion _ (thinChart_mem ⟨hw.le,hw'⟩ hp)).comp
    intro a b eq
    change (a.1,w*a.2) = (b.1,w*b.2) at eq
    obtain ⟨hx,hy⟩ := Prod.mk.inj eq
    exact Prod.ext hx (mul_left_cancel₀ hw.ne' hy)
  increasing := A.increasing
  periodic y hy := A.periodic _ (thinChart_mem (p := (0,y)) ⟨hw.le,hw'⟩ ⟨⟨le_rfl,zero_le_one⟩,hy⟩).2
  embedding := by
    intro p hp q hq eq
    have mem {v : Plane} (hv : v ∈ Ico (0 : ℝ) 1 ×ˢ Icc 0 1) :
        thinChart w v ∈ Ico (0 : ℝ) 1 ×ˢ Icc 0 1 :=
      ⟨hv.1,(thinChart_mem ⟨hw.le,hw'⟩ ⟨Ico_subset_Icc_self hv.1,hv.2⟩).2⟩
    obtain ⟨hx,hy⟩ := Prod.mk.inj (A.embedding (mem hp) (mem hq) eq)
    exact Prod.ext hx (sub_left_inj.mp (mul_left_cancel₀ hw.ne' (add_left_cancel hy)))

private theorem shrink (A : Annulus) {U : Set Space} (op : IsOpen U) (sub : A.support ⊆ U)
    (w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ I : SpaceIsotopy, (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, I.forward (t,x) = x) ∧
      ∀ p ∈ unitSquare, I.forward (1,A.param p) = A.param (thinChart w p) := by
  let width (u : ℝ) := (1-u)+u*w
  have bounds (u : Level) : 0 < width u.val ∧ width u.val ≤ 1 := by
    have hi := u.property.2
    have lo := u.property.1
    dsimp [width]
    constructor
    · by_cases h : u.val = 0
      · simp [h]
      · nlinarith [mul_pos (lt_of_le_of_ne lo (Ne.symm h)) hw]
    · nlinarith [mul_nonneg lo (sub_nonneg.mpr hw')]
  let B (u : Level) := A.narrow (width u) (bounds u).1 (bounds u).2
  let F (z : ℝ × Plane) := A.param (thinChart (width z.1) z.2)
  have sm : ContDiff ℝ ∞ F := A.smooth.comp (by unfold thinChart width; fun_prop)
  obtain ⟨I,fix,ends⟩ := exists_isotopy_of_annulus_family B F sm (fun _ _ ↦ rfl) op
    (fun u _ ⟨p,hp,he⟩ ↦ sub ⟨_,thinChart_mem ⟨(bounds u).1.le,(bounds u).2⟩ hp,he⟩)
    ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩
  refine ⟨I,fix,fun p hp ↦ ?_⟩
  simpa [B,narrow,width,thinChart] using ends p hp

private noncomputable def linearChart (A : Annulus) (p : Plane) : Space :=
  A.param (p.1,1/2) + p.2 • A.radialVector p.1

private theorem smooth_linearChart (A : Annulus) : ContDiff ℝ ∞ A.linearChart :=
  (A.smooth.comp (contDiff_fst.prodMk contDiff_const)).add
    (contDiff_snd.smul (A.contDiff_radialVector.comp contDiff_fst))

private theorem derivative_linearChart (A : Annulus) (s : ℝ) :
    fderiv ℝ A.linearChart (s,0) = fderiv ℝ A.param (s,1/2) := by
  let p := (s,(0 : ℝ))
  let L := fderiv ℝ A.param (s,1/2)
  have fv := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have sv := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have d := ((A.smooth.differentiable (by simp) (s,1/2)).hasFDerivAt.comp p
    (fv.prodMk (hasFDerivAt_const (1/2 : ℝ) p))).add
    (sv.smul (((A.contDiff_radialVector.differentiable (by simp) p.1).hasFDerivAt).comp p fv))
  rw [show fderiv ℝ A.linearChart (s,0) = _ from d.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change L (v.1,0) + ((0 : ℝ) • _ + v.2 • A.radialVector s) = L v
  simp only [zero_smul,zero_add]
  change L (v.1,0) + v.2 • L (0,1) = L v
  rw [← map_smul,← map_add]
  congr 1
  ext <;> simp

/-- Straighten a whole embedded annulus to any sufficiently thin linear
strip of its radial vector, by an isotopy supported in its neighborhood. -/
theorem exists_isotopy_to_radialVector (A : Annulus) {U : Set Space} (op : IsOpen U) (sub : A.support ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → ∃ I : SpaceIsotopy,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, I.forward (t,x) = x) ∧
      ∀ p ∈ unitSquare, I.forward (1,A.param p) = A.param (p.1,1/2) + (ε*(p.2-1/2)) • A.radialVector p.1 := by
  let g (p : Plane) := A.param (p.1,1/2+p.2)
  have sg : ContDiff ℝ ∞ g := A.smooth.comp (by fun_prop)
  let F (z : ℝ × Plane) := (1-z.1) • g z.2 + z.1 • A.linearChart z.2
  have sm : ContDiff ℝ ∞ F := ((contDiff_const.sub contDiff_fst).smul (sg.comp contDiff_snd)).add
    (contDiff_fst.smul (A.smooth_linearChart.comp contDiff_snd))
  have axis (u s : ℝ) : F (u,s,0) = A.param (s,1/2) := by simp [F,g,linearChart,sub_smul]
  have dg (s : ℝ) : fderiv ℝ g (s,0) = fderiv ℝ A.param (s,1/2) := by
    have sh := (hasFDerivAt_id (𝕜 := ℝ) (s,(0 : ℝ))).add_const ((0,1/2) : Plane)
    have h := (A.smooth.differentiable (by simp) ((s,(0 : ℝ))+(0,1/2))).hasFDerivAt.comp (s,(0 : ℝ)) sh
    have same : g = A.param ∘ (fun v : Plane ↦ id v+(0,1/2)) := by
      funext v
      apply congrArg A.param
      exact Prod.ext (add_zero _).symm (add_comm ..)
    rw [same,h.fderiv]
    rw [show ((s,(0 : ℝ))+((0,1/2) : Plane)) = (s,1/2) from Prod.ext (add_zero _) (zero_add _)]
    rfl
  have reg (u s : ℝ) (hs : s ∈ Icc 0 1) : Injective (fderiv ℝ (fun p ↦ F (u,p)) (s,0)) := by
    have h := (((sg.differentiable (by simp) (s,0)).hasFDerivAt.const_smul (1-u)).add
      ((A.smooth_linearChart.differentiable (by simp) (s,0)).hasFDerivAt.const_smul u)).fderiv
    change fderiv ℝ (fun p ↦ F (u,p)) (s,0) = _ at h
    rw [h,dg,derivative_linearChart,← add_smul,sub_add_cancel,one_smul]
    exact A.immersion _ ⟨hs,by norm_num⟩
  obtain ⟨d,hd,existsA⟩ := exists_uniform_annulus_width F sm (fun u _ y hy s ↦ by
    simp only [F,g,linearChart,A.periodic (1/2+y) ⟨by linarith [hy.1],by linarith [hy.2]⟩ s,
      A.periodic (1/2) (by norm_num) s,A.periodic_radialVector s])
    (fun u _ s hs v hv eq ↦ by
      change F (u,s,0) = F (u,v,0) at eq
      rw [axis,axis] at eq
      exact congrArg Prod.fst (A.embedding ⟨hs,by norm_num⟩ ⟨hv,by norm_num⟩ eq))
    (fun u _ ↦ reg u) U op (fun u _ s hs ↦ axis u s ▸ sub ⟨(s,1/2),⟨hs,by norm_num⟩,rfl⟩)
  refine ⟨min 1 d,lt_min zero_lt_one hd,fun ε he hε ↦ ?_⟩
  obtain ⟨J,fixJ,start⟩ := A.shrink op sub ε he (hε.trans (min_le_left ..))
  choose B _ inside chart using existsA ε he (hε.trans (min_le_right ..))
  let E (z : ℝ × Plane) := F (z.1,z.2.1,ε*(z.2.2-1/2))
  have se : ContDiff ℝ ∞ E := sm.comp (by fun_prop)
  obtain ⟨I,fixI,ends⟩ := exists_isotopy_of_annulus_family B E se (fun w x ↦ (chart w x).symm) op inside
    ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩
  refine ⟨J.trans I,fun t ht x hx ↦ (congrArg (fun y ↦ I.forward (t,y)) (fixJ t ht x hx)).trans
    (fixI t ht x hx),fun p hp ↦ ?_⟩
  change I.forward (1,J.forward (1,A.param p)) = _
  rw [start p hp]
  simpa [chart,F,g,linearChart,thinChart] using ends p hp

end Turaev94.RibbonGraphs.Annulus
