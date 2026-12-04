/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusStraightening
public import Turaev94.KirbyCalculus.InvarianceProofs.TransverseFramings
public import Turaev94.KirbyCalculus.InvarianceProofs.FramingLinkingNumber
import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink

/-!
# Framed ribbon neighborhoods of a parametrized knot

Straighten the ribbon, homotope its transverse direction to an integral
rotation of the planar normal, and extend both motions in a chosen neighborhood.
Computing the linking number at the endpoints identifies the rotation integer.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.FramedLinkDiagram

open RibbonGraphs Real Set Function Filter Topology
open scoped ContDiff

private abbrev Plane := ℝ × ℝ
private abbrev Level := Icc (0 : ℝ) 1

variable {m : ℕ} (L : FramedLinkDiagram m) (i : Fin m)

private theorem transverse_radialVector (A : Annulus)
    (core : ∀ s, A.param (s,1/2) = L.curve i (2*π*s)) (θ a : ℝ) :
    A.radialVector (θ/(2*π)) ≠ a • deriv (L.curve i) θ := by
  let W (t : ℝ) := A.radialVector (t/(2*π))
  have pw : Periodic W (2*π) := fun t ↦ by
    simpa [W,add_div,two_pi_pos.ne'] using A.periodic_radialVector (t/(2*π))
  have pd : Periodic (deriv (L.curve i)) (2*π) := fun t ↦ by
    rw [← deriv_comp_add_const,funext (L.periodic_curve i)]
  have pair : Periodic (fun t ↦ (W t,deriv (L.curve i) t)) (2*π) := fun t ↦ Prod.ext (pw t) (pd t)
  obtain ⟨t,ht,eq⟩ := pair.exists_mem_Ico₀ two_pi_pos θ
  change W θ ≠ a • deriv (L.curve i) θ
  rw [show W θ = W t from congrArg Prod.fst eq,show deriv (L.curve i) θ = deriv (L.curve i) t from congrArg Prod.snd eq]
  let s := t/(2*π)
  have hs : (s,(1/2 : ℝ)) ∈ unitSquare :=
    ⟨⟨div_nonneg ht.1 two_pi_pos.le,((div_lt_one two_pi_pos).mpr ht.2).le⟩,by norm_num⟩
  let D := fderiv ℝ A.param (s,1/2)
  have derivEq : deriv (L.curve i) t = D (1/(2*π),0) := by
    have same : L.curve i = fun v ↦ A.param (v/(2*π),1/2) := by
      funext v
      rw [core]
      congr 1
      field_simp
    rw [same]
    exact ((A.smooth.differentiable (by simp) (s,1/2)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).div_const (2*π)).prodMk (hasDerivAt_const t (1/2 : ℝ)))).deriv
  intro he
  change D (0,1) = a • deriv (L.curve i) t at he
  rw [derivEq,← map_smul] at he
  have h := congrArg Prod.snd (A.immersion _ hs he)
  simp at h

private theorem deriv_curve_ne (θ : ℝ) : deriv (L.curve i) θ ≠ 0 := by
  have h := ((L.smooth_plane i).differentiable (by simp) θ).hasDerivAt
  have d := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h).prodMk
    (((L.smooth_depth i).differentiable (by simp) θ).hasDerivAt.neg.prodMk
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h))).deriv
  intro z
  change deriv (L.curve i) θ = _ at d
  rw [z] at d
  apply L.regular i θ
  exact Complex.ext (congrArg Prod.fst d.symm) (congrArg (fun v : Space ↦ v.2.2) d.symm)

private theorem injective_fderiv_linearStrip (N : ℝ → Space) (sm : ContDiff ℝ ∞ N)
    (ne : ∀ t (a : ℝ), N t ≠ a • deriv (L.curve i) t) (s : ℝ) :
    Injective (fderiv ℝ (fun z : Plane ↦ L.curve i (2*π*z.1) + z.2 • N (2*π*z.1)) (s,0)) := by
  let p : Plane := (s,0)
  let θ := 2*π*s
  have ht := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_smul (2*π)
  change HasFDerivAt (fun z : Plane ↦ 2*π*z.1) _ p at ht
  have d := ((((L.contDiff_curve i).differentiable (by simp) θ).hasDerivAt.hasFDerivAt).comp p ht).add
    (hasFDerivAt_snd.smul ((sm.differentiable (by simp) θ).hasFDerivAt.comp p ht))
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ eq
  rw [show fderiv ℝ (fun z : Plane ↦ L.curve i (2*π*z.1) + z.2 • N (2*π*z.1)) (s,0) = _ from d.fderiv] at eq
  have lin : (2*π*x) • deriv (L.curve i) θ + y • N θ = 0 := by
    simpa [ContinuousLinearMap.smulRight_apply,p,θ,← mul_smul,mul_assoc] using eq
  have yz : y = 0 := by
    by_contra hn
    apply ne θ (y⁻¹ * -(2*π*x))
    have h : y • N θ = -(2*π*x) • deriv (L.curve i) θ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right lin
    simpa only [← mul_smul,inv_mul_cancel₀ hn,one_smul] using congrArg (fun v : Space ↦ y⁻¹ • v) h
  rw [yz,zero_smul,add_zero] at lin
  exact Prod.ext ((mul_eq_zero.mp ((smul_eq_zero.mp lin).resolve_right (L.deriv_curve_ne i θ))).resolve_left two_pi_pos.ne') yz

private theorem exists_isotopy_to_twisted_strip (A : Annulus)
    (core : ∀ s, A.param (s,1/2) = L.curve i (2*π*s))
    {U : Set Space} (op : IsOpen U) (sub : A.support ⊆ U) :
    ∃ (k : ℤ) (δ : ℝ), 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∃ (I : SpaceIsotopy) (B : Annulus),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, I.forward (t,x) = x) ∧
      (∀ p ∈ unitSquare, I.forward (1,A.param p) = B.param p) ∧
      ∀ p, B.param p = L.ribbonStrip i k (p.1,ε*(p.2-1/2)) := by
  let W (t : ℝ) := A.radialVector (t/(2*π))
  have pw : Periodic W (2*π) := fun t ↦ by
    simpa [W,add_div,two_pi_pos.ne'] using A.periodic_radialVector (t/(2*π))
  obtain ⟨k,H,sm,per,start,last,transv⟩ := L.exists_homotopy_ribbonDirection i W
    (A.contDiff_radialVector.comp (contDiff_id.div_const _)) pw (L.transverse_radialVector i A core)
  let F (z : ℝ × Plane) := L.curve i (2*π*z.2.1) + z.2.2 • H (z.1,2*π*z.2.1)
  have sf : ContDiff ℝ ∞ F := ((L.contDiff_curve i).comp (contDiff_const.mul contDiff_snd.fst)).add
    (contDiff_snd.snd.smul (sm.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd.fst))))
  obtain ⟨δ,hδ,full⟩ := exists_uniform_annulus_width F sf (fun u _ y _ s ↦ by
      simp only [F,mul_add,mul_one,L.periodic_curve i (2*π*s),per u (2*π*s)])
    (fun u _ s hs v hv eq ↦ by
      have he : A.param (s,1/2) = A.param (v,1/2) := by rw [core,core]; simpa only [F,zero_smul,add_zero] using eq
      exact congrArg Prod.fst (A.embedding ⟨hs,by norm_num⟩ ⟨hv,by norm_num⟩ he))
    (fun u hu s _ ↦ L.injective_fderiv_linearStrip i (fun θ ↦ H (u,θ))
      (sm.comp (contDiff_const.prodMk contDiff_id)) (transv u hu) s)
    U op (fun u _ s hs ↦ by simpa [F,← core] using sub (show A.param (s,1/2) ∈ A.support from ⟨_,⟨hs,by norm_num⟩,rfl⟩))
  obtain ⟨d,hd,straight⟩ := A.exists_isotopy_to_radialVector op sub
  refine ⟨k,min δ d,lt_min hδ hd,fun ε he hε ↦ ?_⟩
  choose B _ inside chart using full ε he (hε.trans (min_le_left ..))
  let E (z : ℝ × Plane) := F (z.1,z.2.1,ε*(z.2.2-1/2))
  obtain ⟨I,fixI,ends⟩ := Annulus.exists_isotopy_of_annulus_family B E (sf.comp (by fun_prop))
    (fun w x ↦ (chart w x).symm) op inside ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩
  obtain ⟨J,fixJ,radial⟩ := straight ε he (hε.trans (min_le_right ..))
  refine ⟨J.trans I,B ⟨1,zero_le_one,le_rfl⟩,fun t ht x hx ↦
    (congrArg (fun y ↦ I.forward (t,y)) (fixJ t ht x hx)).trans (fixI t ht x hx),fun p hp ↦ ?_,fun p ↦ ?_⟩
  · change I.forward (1,J.forward (1,A.param p)) = _
    rw [radial p hp,core]
    have eq : (B ⟨0,le_rfl,zero_le_one⟩).param p =
        L.curve i (2*π*p.1) + (ε*(p.2-1/2)) • A.radialVector p.1 := by
      simp [chart,F,start,W,two_pi_pos.ne']
    rw [← eq]
    exact ends p hp
  · simp [chart,F,last,LinkProjection.ribbonStrip]

/-- An annular neighborhood with the given parametrized core and linking
number is isotopic to every sufficiently thin strip of the prescribed framing.
The endpoint matches the entire chart, and the isotopy fixes the complement
of any specified open neighborhood of the annulus. -/
theorem exists_isotopy_to_framed_strip (A : Annulus)
    (core : ∀ s, A.param (s,1/2) = L.curve i (2*π*s))
    (linking : (A.parallelCurve ⟨1,zero_le_one,le_rfl⟩).HasLinkingNumber
      (A.parallelCurve ⟨0,le_rfl,zero_le_one⟩) (L.framing i))
    {U : Set Space} (op : IsOpen U) (sub : A.support ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → ∃ I : SpaceIsotopy,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, I.forward (t,x) = x) ∧
      ∀ p ∈ unitSquare, I.forward (1,A.param p) =
        L.ribbonStrip i (L.framing i - L.writhe i) (p.1,ε*(p.2-1/2)) := by
  obtain ⟨k,δ,pos,all⟩ := L.exists_isotopy_to_twisted_strip i A core op sub
  obtain ⟨J,B,_,ends,chart⟩ := all δ pos le_rfl
  have image (v : Level) : (A.parallelCurve v).map J = B.parallelCurve v := by
    apply PeriodicSpaceCurve.ext
    funext s
    let t := toIcoMod zero_lt_one 0 s
    have ht : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _)
    have shift (Q : Annulus) : Q.param (t,v) = Q.param (s,v) := (Q.periodic _ v.property).sub_zsmul_eq _
    change J.forward (1,A.param (s,v)) = B.param (s,v)
    rw [← shift A,← shift B,ends _ ⟨ht,v.property⟩]
  let top : Level := ⟨1,zero_le_one,le_rfl⟩
  let low : Level := ⟨0,le_rfl,zero_le_one⟩
  have lt : low < top := zero_lt_one' ℝ
  have lk := ((PeriodicSpaceCurve.LinkHomotopic.map (Annulus.disjoint_parallelCurve (A := A) lt.ne') J).hasLinkingNumber_iff _).mp linking
  rw [image,image] at lk
  let M : FramedLinkDiagram m := {L with framing := fun j ↦ L.writhe j + k}
  have rotation : M.framing i - M.writhe i = k := by change L.writhe i + k - L.writhe i = k; omega
  have computed := M.hasLinkingNumber_transported_strip i B SpaceIsotopy.refl pos
    (fun p ↦ by rw [rotation]; exact chart p) top low lt
  have fr : L.framing i = L.writhe i + k := lk.unique computed
  have keq : L.framing i - L.writhe i = k := by omega
  rw [keq]
  refine ⟨δ,pos,fun ε he hε ↦ ?_⟩
  obtain ⟨I,Q,fix,agree,params⟩ := all ε he hε
  exact ⟨I,fix,fun p hp ↦ (agree p hp).trans (params p)⟩

end Turaev94.KirbyCalculus.FramedLinkDiagram
