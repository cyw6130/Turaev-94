/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AngularCrossingSum
public import Turaev94.KirbyCalculus.InvarianceProofs.AnnularLinking
public import Turaev94.KirbyCalculus.InvarianceProofs.BlackboardParallels
public import Turaev94.KirbyCalculus.InvarianceProofs.PushOffWrithe

/-!
# Absolute framing and sliced writhe as linking numbers

Compute a linking number using a thin regular drawing, then move the two
radial levels inside the embedded annulus. This gives the actual boundary
value even when the boundary itself has a singular planar projection.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function Real Topology Filter
open scoped ContDiff

private abbrev Level := Icc (0 : ℝ) 1
private noncomputable def middle : Level := ⟨1/2,by norm_num⟩

private theorem parallel_radians (A : Annulus) (r : Level)
    (hc : ContDiff ℝ ∞ (A.radianCircle r)) :
    PeriodicSpaceCurve.ofRadians (A.radianCircle r) hc (A.periodic_radianCircle r) 0 = A.parallelCurve r := by
  apply PeriodicSpaceCurve.ext
  funext t
  change A.param ((2*π*t+0)/(2*π),r.val) = A.param (t,r.val)
  congr 2
  rw [add_zero]
  field_simp

/-- Any two distinct radial circles in a completely sliced blackboard annulus
have linking number equal to the measured writhe, including the actual core
and either boundary circle. Both circles traverse increasing chart angles. -/
theorem hasLinkingNumber_annulusWrithe {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    (d : D.SlicedProjection) (a : Fin G.surface.annuli) (r s : Icc (0 : ℝ) 1) (ne : r ≠ s) :
    let A := G.surface.annulus a
    (A.parallelCurve r).HasLinkingNumber (A.parallelCurve s) (annulusWrithe d a) := by
  let A := G.surface.annulus a
  have hc (v : Level) : ContDiff ℝ ∞ (A.radianCircle v) :=
    A.smooth.comp ((contDiff_id.div_const _).prodMk contDiff_const)
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), middle ≠ Annulus.radialLevel t →
      (A.parallelCurve middle).HasLinkingNumber (A.parallelCurve (Annulus.radialLevel t)) (annulusWrithe d a) := by
    filter_upwards [eventually_parallel_crossing_sum_annulusWrithe d a] with t data hne
    obtain ⟨S,mem,reg,sum⟩ := data
    let v := Annulus.radialLevel t
    have sep : Disjoint (range (A.radianCircle middle)) (range (A.radianCircle v)) :=
      (Annulus.disjoint_parallelCurve (A := A) hne).mono
        (range_comp_subset_range (fun z : ℝ ↦ z/(2*π)) (A.parallelCurve middle).point)
        (range_comp_subset_range (fun z : ℝ ↦ z/(2*π)) (A.parallelCurve v).point)
    have h := A.radialParallel.hasLinkingNumber_of_crossings (hc middle) (A.periodic_radianCircle _) t sep S mem reg
    change (PeriodicSpaceCurve.ofRadians (A.radianCircle middle) (hc _) _ 0).HasLinkingNumber
      (PeriodicSpaceCurve.ofRadians (A.radianCircle v) (hc _) _ 0) _ at h
    rw [parallel_radians,parallel_radians,sum] at h
    exact h
  rcases lt_or_gt_of_ne ne with lt | gt
  · have inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
    obtain ⟨t,ht,good⟩ := (inside.and (small.filter_mono nhdsWithin_le_nhds)).exists
    have ord : middle < Annulus.radialLevel t := by
      change (1/2 : ℝ) < (1+sin t)/2
      linarith [sin_pos_of_pos_of_lt_pi ht.1 ht.2]
    exact ((A.linkHomotopic_parallelCurves ord lt).hasLinkingNumber_iff _).mp (good ord.ne)
  · have inside : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-π) 0 := Ioo_mem_nhdsLT (neg_lt_zero.mpr pi_pos)
    obtain ⟨t,ht,good⟩ := (inside.and (small.filter_mono nhdsWithin_le_nhds)).exists
    have ord : Annulus.radialLevel t < middle := by
      change (1+sin t)/2 < (1/2 : ℝ)
      linarith [sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1]
    exact ((A.linkHomotopic_parallelCurves ord gt).swap.hasLinkingNumber_iff _).mp (good ord.ne')

/-- The linking number of a higher and a lower radial circle in the transported
framed input strip is its prescribed absolute framing. The radial width can be
arbitrary subject to the chart being an embedded annulus. -/
theorem FramedLinkDiagram.hasLinkingNumber_transported_strip {m : ℕ} (L : FramedLinkDiagram m)
    (i : Fin m) (A : Annulus) (J : SpaceIsotopy) {ε : ℝ} (pos : 0 < ε)
    (chart : ∀ u, A.param u = J.forward (1,L.ribbonStrip i (L.framing i - L.writhe i)
      (u.1,ε*(u.2-1/2)))) (r s : Icc (0 : ℝ) 1) (ord : s < r) :
    (A.parallelCurve r).HasLinkingNumber (A.parallelCurve s) (L.framing i) := by
  let k := L.framing i - L.writhe i
  have inside : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-ε/2) 0 := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨d,hd,S,mem,reg,sum⟩ := (inside.and (L.eventually_pushOff_crossing_sum_framing i)).exists
  let v : Level := ⟨d/ε+1/2,by
    have lo : -(1/2 : ℝ) < d/ε := (lt_div_iff₀ pos).mpr (by linarith [hd.1])
    have hi := div_neg_of_neg_of_pos hd.2 pos
    constructor <;> linarith⟩
  have low : v < middle := by change d/ε+1/2 < (1/2 : ℝ); linarith [div_neg_of_neg_of_pos hd.2 pos]
  have width : ε*(v.val-1/2) = d := by dsimp [v]; field_simp; ring
  let g := L.pushOff i k d
  have hg : ContDiff ℝ ∞ g := (L.contDiff_pushOff i k).comp (contDiff_const.prodMk contDiff_id)
  let c₀ := PeriodicSpaceCurve.ofRadians (L.curve i) (L.contDiff_curve i) (L.periodic_curve i) 0
  let c₁ := PeriodicSpaceCurve.ofRadians g hg (L.periodic_pushOff i k d) 0
  have image₀ : c₀.map J = A.parallelCurve middle := by
    apply PeriodicSpaceCurve.ext
    funext t
    change J.forward (1,L.curve i (2*π*t+0)) = A.param (t,1/2)
    simp [chart,LinkProjection.ribbonStrip]
  have image₁ : c₁.map J = A.parallelCurve v := by
    apply PeriodicSpaceCurve.ext
    funext t
    change J.forward (1,L.pushOff i k d (2*π*t+0)) = A.param (t,v.val)
    rw [chart,add_zero,LinkProjection.pushOff_eq_ribbonStrip,width]
  have sep : Disjoint (range c₀.point) (range c₁.point) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,he⟩
    have eq : (c₁.map J).point y = (c₀.map J).point x := congrArg (fun p ↦ J.forward (1,p)) he
    rw [image₀,image₁] at eq
    exact disjoint_left.mp (Annulus.disjoint_parallelCurve (A := A) low.ne') (mem_range_self x) ⟨y,eq⟩
  have raw : Disjoint (range (L.curve i)) (range g) := by
    apply sep.mono
    · rintro _ ⟨x,rfl⟩
      exact ⟨x/(2*π),congrArg (L.curve i) (by change 2*π*(x/(2*π))+0 = x; rw [add_zero]; field_simp)⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨x/(2*π),congrArg g (by change 2*π*(x/(2*π))+0 = x; rw [add_zero]; field_simp)⟩
  have value := (L.pushOffParallel i k).hasLinkingNumber_of_crossings (L.contDiff_curve i) (L.periodic_curve i) d raw S mem reg
  change c₀.HasLinkingNumber c₁ (∑ x ∈ S, L.pushOffCrossingSign i k d x) at value
  rw [sum] at value
  have ambient := (PeriodicSpaceCurve.LinkHomotopic.map sep J).hasLinkingNumber_iff (L.framing i) |>.mp value
  rw [image₀,image₁] at ambient
  exact ((A.linkHomotopic_parallelCurves low ord).swap.hasLinkingNumber_iff _).mp ambient

end Turaev94.KirbyCalculus
