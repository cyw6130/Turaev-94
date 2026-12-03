/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FiniteExtrema

/-!
# Regular core projections after a slab isotopy

A horizontal shear leaves the Morse height unchanged. At each of its finitely
many critical parameters, immersion of the space curve excludes at most one
shear coefficient. The shear is stationary on both boundary planes and on the
whole picture plane. The same isotopy works for all the bands and annuli.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

namespace HorizontalShear

/-- Time-dependent horizontal displacement on the ambient space. -/
def move (b : ℝ) (p : ℝ × Space) : Space :=
  (p.2.1 + p.1 * b * (p.2.2.2 * (1 - p.2.2.2)) * p.2.2.1, p.2.2)

theorem contDiff_move (b : ℝ) : ContDiff ℝ ∞ (move b) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2.1) := contDiff_snd.fst
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2.2.2) := contDiff_snd.snd.snd
  have hy : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ p.2.2.1) := contDiff_snd.snd.fst
  exact (hx.add (((contDiff_fst.mul contDiff_const).mul
    (hz.mul (contDiff_const.sub hz))).mul hy)).prodMk contDiff_snd.snd

/-- Height-preserving shear with a factor vanishing on both boundary planes. -/
def ambientIsotopy (b : ℝ) : AmbientIsotopy where
  forward := move b
  backward p := move b (-p.1, p.2)
  smooth := contDiff_move b
  smooth_inv := (contDiff_move b).comp (contDiff_fst.neg.prodMk contDiff_snd)
  maps_slab _ _ _ h := h
  inv_maps_slab _ _ _ h := h
  left_inv t _ p _ := Prod.ext (by dsimp [move]; ring) rfl
  right_inv t _ p _ := Prod.ext (by dsimp [move]; ring) rfl
  start p _ := Prod.ext (by simp [move]) rfl
  fixed t _ p hp := Prod.ext (by rcases hp with h | h <;> simp [move, h]) rfl

theorem endpoint_apply (b : ℝ) (p : Space) :
    (ambientIsotopy b).endpoint p = (p.1 + b * (p.2.2 * (1 - p.2.2)) * p.2.1, p.2) := by
  simp only [ambientIsotopy, AmbientIsotopy.endpoint, move, one_mul]

/-- At a horizontal tangent, the width factor contributes no derivative term. -/
private theorem abscissa_velocity {c : ℝ → Space} {v : ℝ} (b : ℝ)
    (hd : DifferentiableAt ℝ c v) (hz : deriv (fun u ↦ (c u).2.2) v = 0) :
    deriv (fun u ↦ ((ambientIsotopy b).endpoint (c u)).1) v =
      deriv (fun u ↦ (c u).1) v +
        b * ((c v).2.2 * (1 - (c v).2.2)) * deriv (fun u ↦ (c u).2.1) v := by
  let z u := (c u).2.2
  have dz : HasDerivAt z 0 v := hz ▸ hd.snd.snd.hasDerivAt
  have dw := dz.mul ((hasDerivAt_const v (1 : ℝ)).sub dz)
  simp only [zero_mul, mul_zero, sub_zero, add_zero] at dw
  have dt := hd.fst.hasDerivAt.add ((dw.const_mul b).mul hd.snd.fst.hasDerivAt)
  simpa only [endpoint_apply, Pi.add_def, Pi.sub_def, Pi.mul_def, z, mul_zero, zero_mul,
    zero_add] using dt.deriv

end HorizontalShear

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem moved_velocity_ne_zero (I : AmbientIsotopy) (p : G.CorePoint)
    (hp : G.coreCurve p.1 p.2.val ∈ slab) :
    deriv (I.endpoint ∘ G.coreCurve p.1) p.2.val ≠ 0 := by
  let q := G.coreCurve p.1 p.2.val
  let v := deriv (G.coreCurve p.1) p.2.val
  have h := (I.differentiable_endpoint q).hasFDerivAt.comp_hasDerivAt p.2.val
    (((G.contDiff_coreCurve p.1).differentiable (by decide) _).hasDerivAt)
  intro hzero
  have he : fderiv ℝ I.endpoint q v = 0 := h.deriv.symm.trans hzero
  have inv := congrArg Prod.snd (I.leftInvOn_tangentEndpoint (x := (q,v)) hp)
  change fderiv ℝ I.symm.endpoint (I.endpoint q) (fderiv ℝ I.endpoint q v) = v at inv
  rw [he, map_zero] at inv
  exact G.deriv_coreCurve_ne_zero p inv.symm

private theorem interior_endpoint (I : AmbientIsotopy) {q : Space} (hq : q.2.2 ∈ Ioo 0 1) :
    (I.endpoint q).2.2 ∈ Ioo 0 1 := by
  have hs : q ∈ slab := ⟨hq.1.le,hq.2.le⟩
  have h : (I.endpoint q).2.2 ∈ Icc 0 1 := I.maps_slab 1 (by constructor <;> norm_num) hs
  have hn (hb : (I.endpoint q).2.2 = 0 ∨ (I.endpoint q).2.2 = 1) : False := by
    have he : I.endpoint q = q :=
      (I.symm.fixed 1 (by constructor <;> norm_num) (I.endpoint q) hb).symm.trans
        (I.leftInvOn_endpoint hs)
    rw [he] at hb
    exact hb.elim hq.1.ne' hq.2.ne
  exact ⟨h.1.lt_of_ne (fun he ↦ hn (.inl he.symm)), h.2.lt_of_ne (fun he ↦ hn (.inr he))⟩

/-- A single smooth isotopy relative to the boundary gives an immersed core projection
and a finite set of nondegenerate interior extrema, simultaneously on every strand. -/
theorem exists_regular_morse_core_projection :
    ∃ I : AmbientIsotopy, let c (r : G.Strand) := I.endpoint ∘ G.coreCurve r
      let z (r : G.Strand) := fun u ↦ (c r u).2.2
      (∀ p : G.CorePoint, deriv (picture ∘ c p.1) p.2.val ≠ 0) ∧
      {p : G.CorePoint | deriv (z p.1) p.2.val = 0}.Finite ∧
      ∀ p : G.CorePoint, deriv (z p.1) p.2.val = 0 → G.InteriorParameter p ∧
        ((IsLocalMin (z p.1) p.2.val ∧ 0 < deriv (deriv (z p.1)) p.2.val) ∨
        (IsLocalMax (z p.1) p.2.val ∧ deriv (deriv (z p.1)) p.2.val < 0)) := by
  obtain ⟨a, _, hf, hm⟩ := G.exists_tiltedHeight_finite_extrema zero_lt_one
  let I := HeightTilt.ambientIsotopy a
  let c (r : G.Strand) := I.endpoint ∘ G.coreCurve r
  let crit := {p : G.CorePoint | deriv (G.tiltedHeight a p.1) p.2.val = 0}
  let dx (p : G.CorePoint) := deriv (fun u ↦ (c p.1 u).1) p.2.val
  let dy (p : G.CorePoint) := deriv (fun u ↦ (c p.1 u).2.1) p.2.val
  let width (p : G.CorePoint) := (c p.1 p.2.val).2.2 * (1 - (c p.1 p.2.val).2.2)
  let bad (p : G.CorePoint) := -(dx p) / (width p * dy p)
  obtain ⟨b, hb⟩ := (hf.image bad).exists_notMem
  refine ⟨I.trans (HorizontalShear.ambientIsotopy b), fun p h ↦ ?_, hf, hm⟩
  let t := p.2.val
  have hd := (I.differentiable_endpoint.comp ((G.contDiff_coreCurve p.1).differentiable
    (by decide))) t
  let s := (HorizontalShear.ambientIsotopy b).endpoint ∘ c p.1
  have hs : DifferentiableAt ℝ s t :=
    ((HorizontalShear.ambientIsotopy b).differentiable_endpoint _).comp t hd
  have hp := (hs.fst.hasDerivAt.prodMk hs.snd.snd.hasDerivAt).deriv.symm.trans h
  have hz : p ∈ crit := congrArg Prod.snd hp
  have hv := G.core_height_interior (hm p hz).1
  have hw := interior_endpoint I hv
  have hw' : width p ≠ 0 := mul_ne_zero hw.1.ne' (sub_pos.mpr hw.2).ne'
  have he := (HorizontalShear.abscissa_velocity b hd hz).symm.trans (congrArg Prod.fst hp)
  change dx p + b * width p * dy p = 0 at he
  by_cases hy : dy p = 0
  · rw [hy, mul_zero, add_zero] at he
    have hh := (hd.fst.hasDerivAt.prodMk
      (hd.snd.fst.hasDerivAt.prodMk hd.snd.snd.hasDerivAt)).deriv
    exact G.moved_velocity_ne_zero I p ⟨hv.1.le,hv.2.le⟩
      (hh.trans (Prod.ext he (Prod.ext hy hz)))
  · apply hb
    refine ⟨p, hz, (div_eq_iff (mul_ne_zero hw' hy)).mpr ?_⟩
    linear_combination -he

end RibbonSurface

end Turaev94.RibbonGraphs
