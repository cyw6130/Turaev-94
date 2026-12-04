/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ParallelWrithe
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Covering.AddCircle

/-!
# Mixed crossing counts for a thin framed push-off

Track each old self-overcrossing on the torus of angular parameters. The
implicit function theorem continues each transverse pair and compactness
excludes additional off-diagonal crossings. The equal-parameter crossings
contribute the integral rotation of the normal field.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Function Set Real Filter Topology
open scoped ContDiff

noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev Torus := Real.Angle × Real.Angle

namespace LinkProjection

variable {m : ℕ} (L : LinkProjection m) (i : Fin m) (k : ℤ)

theorem periodic_pushOff (d : ℝ) : Periodic (L.pushOff i k d) (2*π) :=
  fun t ↦ by simp only [pushOff,L.periodic_curve i t,L.periodic_ribbonDirection i k t]

theorem contDiff_pushOff : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ L.pushOff i k p.1 p.2) :=
  ((L.contDiff_curve i).comp contDiff_snd).add
    (contDiff_fst.smul ((L.contDiff_ribbonDirection i k).comp contDiff_snd))

/-- The periodic parallel determined by an integral rotation of the normal. -/
def pushOffParallel : PeriodicParallel (L.curve i) where
  point z := L.pushOff i k z.1 z.2
  smooth := L.contDiff_pushOff i k
  periodic := L.periodic_pushOff i k
  central s := by simp [pushOff]

/-- Ordered angular pairs at which the core passes over the displaced curve. -/
def pushOffOvercrossings (d : ℝ) : Set (Real.Angle × Real.Angle) :=
  (L.pushOffParallel i k).overcrossings (L.periodic_curve i) d

/-- Overpass-first sign test used by the diagram writhe. -/
def pushOffCrossingSign (d : ℝ) (x : Real.Angle × Real.Angle) : ℤ :=
  (L.pushOffParallel i k).crossingSign (L.periodic_curve i) d x

end LinkProjection

private def angles (w : Plane) : Torus := ((w.1 : Real.Angle),(w.2 : Real.Angle))

private instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

private noncomputable def rep (a : Real.Angle) : Ico (0 : ℝ) (2*π) :=
  ⟨(AddCircle.equivIco (2*π) 0 a).val,by simpa using (AddCircle.equivIco (2*π) 0 a).property⟩

private theorem angle_rep (a : Real.Angle) : ((rep a).val : Real.Angle) = a :=
  AddCircle.coe_equivIco

namespace FramedLinkDiagram

variable {m : ℕ} (L : FramedLinkDiagram m) (i : Fin m) (k : ℤ)

private theorem over_angles (d : ℝ) (w : Plane) :
    angles w ∈ L.pushOffOvercrossings i k d ↔
      picture (L.curve i w.1) = picture (L.pushOff i k d w.2) ∧
        (L.curve i w.1).2.1 < (L.pushOff i k d w.2).2.1 := Iff.rfl

private theorem exists_diagonal_sum {d : ℝ} (hd : d < 0) :
    ∃ S : Finset Torus, (∀ a, a ∈ S ↔ a ∈ L.pushOffOvercrossings i k d ∧ a.1 = a.2) ∧
      (∀ a ∈ S, (L.pushOffParallel i k).crossingArea (L.periodic_curve i) d a ≠ 0) ∧
      ∑ a ∈ S, L.pushOffCrossingSign i k d a = k := by
  classical
  obtain ⟨D,mem,sum⟩ := L.exists_diagonalOvercrossings_sum_eq i k hd
  let diag (t : ℝ) := angles (t,t)
  refine ⟨D.image diag,fun a ↦ ?_,?_,?_⟩
  · constructor
    · rintro h
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(L.over_angles i k d (t,t)).mpr ((mem _).mp ht).2,rfl⟩
    · rintro ⟨ha,he⟩
      let t := rep a.1
      have eq : diag t = a := Prod.ext (angle_rep _) ((angle_rep _).trans he)
      have raw : angles (t,t) ∈ L.pushOffOvercrossings i k d := by
        change diag t ∈ _
        rwa [eq]
      exact Finset.mem_image.mpr ⟨t,(mem _).mpr ⟨t.property,(L.over_angles i k d (t,t)).mp raw⟩,eq⟩
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    have over := ((mem _).mp ht).2
    have hk : (k : ℝ) ≠ 0 := by
      have eq := (L.isDiagonalOvercrossing_iff i k hd t).mp over
      intro hz
      simp [hz] at eq
    change pictureArea (deriv (picture ∘ L.curve i) t) (deriv (picture ∘ L.pushOff i k d) t) ≠ 0
    rw [L.pictureArea_pushOff_of_isDiagonalOvercrossing i k hd over]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd.ne) hk)
      (Complex.normSq_pos.mpr (L.regular i t)).ne'
  · rw [Finset.sum_image]
    · exact sum
    · intro t ht u hu he
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
        (by simpa using ((mem t).mp ht).1) (by simpa using ((mem u).mp hu).1)).mp (congrArg Prod.fst he)

/-- The total overcrossing count of the core above its sufficiently thin lower
push-off equals the original self-writhe plus the integral rotation of the strip. -/
theorem eventually_pushOff_crossing_sum :
    ∀ᶠ d in 𝓝[<] (0 : ℝ), ∃ S : Finset (Real.Angle × Real.Angle),
      (∀ a, a ∈ S ↔ a ∈ L.pushOffOvercrossings i k d) ∧
      (∀ a ∈ S, (L.pushOffParallel i k).crossingArea (L.periodic_curve i) d a ≠ 0) ∧
      ∑ a ∈ S, L.pushOffCrossingSign i k d a = L.writhe i + k := by
  classical
  filter_upwards [(L.eventually_parallel_offDiagonal_sum i (L.pushOffParallel i k) (fun t _ ↦ L.eventually_eq_angle_of_pushOff_picture_eq i k t)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d off hd
  obtain ⟨A,hA,rA,sA⟩ := off
  obtain ⟨B,hB,rB,sB⟩ := L.exists_diagonal_sum i k hd
  change ∀ a, a ∈ A ↔ a ∈ L.pushOffOvercrossings i k d ∧ a.1 ≠ a.2 at hA
  change ∑ a ∈ A, L.pushOffCrossingSign i k d a = L.writhe i at sA
  have sep : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb ↦ ((hA _).mp ha).2 ((hB _).mp hb).2
  refine ⟨A ∪ B,fun a ↦ ?_,fun a ha ↦ (Finset.mem_union.mp ha).elim (rA a) (rB a),?_⟩
  · rw [Finset.mem_union,hA,hB,← and_or_left]
    exact ⟨And.left, fun h ↦ ⟨h, ne_or_eq ..⟩⟩
  · rw [Finset.sum_union sep,sA,sB]

/-- In the strip used by the framed-union construction, the mixed signed count
of the core above its lower radial push-off is the prescribed absolute framing. -/
theorem eventually_pushOff_crossing_sum_framing :
    ∀ᶠ d in 𝓝[<] (0 : ℝ), ∃ S : Finset (Real.Angle × Real.Angle),
      (∀ a, a ∈ S ↔ a ∈ L.pushOffOvercrossings i (L.framing i - L.writhe i) d) ∧
      (∀ a ∈ S, (L.pushOffParallel i (L.framing i - L.writhe i)).crossingArea (L.periodic_curve i) d a ≠ 0) ∧
      ∑ a ∈ S, L.pushOffCrossingSign i (L.framing i - L.writhe i) d a = L.framing i := by
  simpa only [add_sub_cancel] using L.eventually_pushOff_crossing_sum i (L.framing i - L.writhe i)

end FramedLinkDiagram
end
end Turaev94.KirbyCalculus
