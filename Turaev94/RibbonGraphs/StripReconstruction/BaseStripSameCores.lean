/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BaseStripBandMotion
import Turaev94.RibbonGraphs.StripReconstruction.BendIsotopy
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Comparison along common parametrized band cores

When two charts agree along the middle line, their longitudinal velocities
agree there as well. The projected area of their interpolated tangent frame
is therefore affine in time. Positive framing suffices along the middle line;
the two full charts can differ everywhere outside that line and the end collars.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter CategoryTheory
open scoped ContDiff Topology

private def interpolate (A B : (ℝ × ℝ) → Space) (a : ℝ) (p : ℝ × ℝ) : Space :=
  A p + a • (B p - A p)

private theorem interp_eq {A B : (ℝ × ℝ) → Space} {p : ℝ × ℝ} (eq : A p = B p) (a : ℝ) :
    interpolate A B a p = A p := by simp [interpolate,eq]

private theorem core_velocity_eq {A B : (ℝ × ℝ) → Space} (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B)
    (core : ∀ t ∈ Icc (0:ℝ) 1, A (1/2,t) = B (1/2,t)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    fderiv ℝ A (1/2,t) (0,1) = fderiv ℝ B (1/2,t) (0,1) := by
  have d := (hasDerivAt_const t (1/2:ℝ)).prodMk (hasDerivAt_id t)
  have da := (sa.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t d
  have db := (sb.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t d
  have h := da.hasDerivWithinAt.congr (fun y hy ↦ (core y hy).symm) (core _ ht).symm
  exact (h.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm.trans
    (db.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht))

private theorem interpolate_rank {A B : (ℝ × ℝ) → Space} (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B)
    {p : ℝ × ℝ} (pa : 0 < projectedJacobian A p) (pb : 0 < projectedJacobian B p)
    (same : fderiv ℝ A p (0,1) = fderiv ℝ B p (0,1)) {a : ℝ} (ha : a ∈ Icc 0 1) :
    Injective (fderiv ℝ (interpolate A B a) p) := by
  let L := fderiv ℝ A p
  let M := fderiv ℝ B p
  have da := (sa.differentiable (by decide) p).hasFDerivAt
  have db := (sb.differentiable (by decide) p).hasFDerivAt
  have eq := (da.add ((db.sub da).const_smul a)).fderiv
  have area : projectedJacobian (interpolate A B a) p =
      (1-a) * projectedJacobian A p + a * projectedJacobian B p := by
    change pictureArea (picture (fderiv ℝ (interpolate A B a) p (1,0)))
      (picture (fderiv ℝ (interpolate A B a) p (0,1))) = _
    rw [show fderiv ℝ (interpolate A B a) p = L + a • (M-L) from eq]
    change pictureArea (picture (L (1,0) + a • (M (1,0) - L (1,0))))
      (picture (L (0,1) + a • (M (0,1) - L (0,1)))) =
      (1-a)*pictureArea (picture (L (1,0))) (picture (L (0,1))) +
        a*pictureArea (picture (M (1,0))) (picture (M (0,1)))
    rw [← show L (0,1) = M (0,1) from same,sub_self,smul_zero,add_zero]
    simp only [pictureArea,picture,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    ring
  apply Bend.injective_of_jacobian_pos
  rw [← pictureArea_eq_orientedVolume]
  change 0 < projectedJacobian (interpolate A B a) p
  rw [area]
  rcases ha.1.eq_or_lt with eq | lt
  · simpa [← eq] using pa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) pa.le) (mul_pos lt pb)

/-- Identical parametrized cores and agreement of the material charts near both
ends yield a relative ambient matching of every band. The endpoint fixes the
coupon supports. Only the central Jacobians have to be positive. -/
theorem exists_isotopy_of_same_band_cores {k l : ℕ} (G H : RibbonSurface k l)
    (e : Fin G.bands ≃ Fin H.bands)
    (coupons : (⋃ j, (G.coupon j).support) = ⋃ j, (H.coupon j).support)
    (core : ∀ i t, t ∈ Icc (0:ℝ) 1 → (G.band i).param (1/2,t) = (H.band (e i)).param (1/2,t))
    (framingG : ∀ i t, t ∈ Icc (0:ℝ) 1 → 0 < projectedJacobian (G.band i).param (1/2,t))
    (framingH : ∀ i t, t ∈ Icc (0:ℝ) 1 → 0 < projectedJacobian (H.band i).param (1/2,t))
    {δ : ℝ} (pos : 0 < δ)
    (ends : ∀ i p, p ∈ unitSquare → p.2 ∉ Icc δ (1-δ) → (G.band i).param p = (H.band (e i)).param p) :
    ∃ I : AmbientIsotopy, (∀ j, EqOn I.endpoint id (G.coupon j).support) ∧
      ∀ i, EqOn (I.endpoint ∘ (G.band i).param) (H.band (e i)).param unitSquare := by
  let P i := interpolate (G.band i).param (H.band (e i)).param
  have sm (i) : ContDiff ℝ ∞ (uncurry (P i)) := ((G.band i).smooth.comp contDiff_snd).add
    (contDiff_fst.smul (((H.band (e i)).smooth.comp contDiff_snd).sub ((G.band i).smooth.comp contDiff_snd)))
  have atZero i p : P i 0 p = (G.band i).param p := by simp [P,interpolate]
  have atOne i p : P i 1 p = (H.band (e i)).param p := by simp [P,interpolate]
  have spine i a : EqOn (P i a) (G.band i).param bandCoreAndBases := by
    intro p hp
    apply interp_eq
    rcases hp with ⟨hw,ht⟩ | ⟨hw,ht⟩
    · exact (show p = (1/2,p.2) from Prod.ext hw rfl) ▸ core i _ ht
    · apply ends i p (bandCoreAndBases_subset_square (.inr ⟨hw,ht⟩))
      rcases ht with lo | hi
      · exact fun h ↦ pos.not_ge ((show p.2 = 0 from lo) ▸ h.1)
      · exact fun h ↦ (sub_lt_self 1 pos).not_ge ((show p.2 = 1 from hi) ▸ h.2)
  apply exists_isotopy_of_band_core_motion G H e coupons P sm (fun i p _ ↦ atZero i p)
    (fun i p _ ↦ atOne i p) _ _ _ _ pos
  · intro i a _ p hp off
    exact (interp_eq (ends i p hp off) a).trans (atZero i p).symm
  · intro i a _ t ht central
    let q : G.CorePoint := ⟨.inl i,t,ht⟩
    have inner : t ∈ Ioo 0 1 := ⟨pos.trans_le central.1,central.2.trans_lt (sub_lt_self 1 pos)⟩
    rw [show P i a (1/2,t) = (G.band i).param (1/2,t) from interp_eq (core i t ht) a]
    refine ⟨G.core_height_interior (p := q) inner,fun j hj ↦ ?_⟩
    obtain ⟨side,_,_,_,x,hx,eq⟩ := (G.band_coupon i j _).mp ⟨⟨(1/2,t),⟨by norm_num,ht⟩,rfl⟩,hj⟩
    have h := (G.band i).embedding (show (x,side.coordinate) ∈ unitSquare from
      ⟨hx,by cases side <;> norm_num [Base.coordinate]⟩) ⟨by norm_num,ht⟩ eq
    cases side with
    | bottom => exact inner.1.ne (congrArg Prod.snd h)
    | top => exact inner.2.ne' (congrArg Prod.snd h)
  · intro i a ha p hp
    have hs (A : RibbonSurface k l) (j : Fin A.bands) := A.in_slab _ (.inl (.inl (mem_iUnion.mpr ⟨j,p,hp,rfl⟩)))
    have cv := convex_Icc (0:ℝ) 1 (hs G i) (hs H (e i)) (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a)
    change _ + a * (_ - _) ∈ Icc (0:ℝ) 1
    convert cv using 1
    simp only [smul_eq_mul]
    ring
  · intro i a ha p hp
    rcases hp with ⟨hw,ht⟩ | ⟨hw,ht⟩
    · have pe : p = (1/2,p.2) := Prod.ext hw rfl
      rw [pe]
      exact interpolate_rank (G.band i).smooth (H.band (e i)).smooth (framingG i _ ht)
        (framingH (e i) _ ht) (core_velocity_eq (G.band i).smooth (H.band (e i)).smooth (core i) ht) ha
    · have out : p.2 ∉ Icc δ (1-δ) := by
        rcases ht with lo | hi
        · exact fun h ↦ pos.not_ge ((show p.2 = 0 from lo) ▸ h.1)
        · exact fun h ↦ (sub_lt_self 1 pos).not_ge ((show p.2 = 1 from hi) ▸ h.2)
      have hp := bandCoreAndBases_subset_square (.inr ⟨hw,ht⟩)
      have near : (P i a) =ᶠ[𝓝[unitSquare] p] (G.band i).param := by
        have event : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 ∉ Icc δ (1-δ) :=
          (isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds out
        filter_upwards [self_mem_nhdsWithin,event.filter_mono nhdsWithin_le_nhds] with q hq off
        exact interp_eq (ends i q hq off) a
      have eq := near.fderivWithin_eq_of_mem (𝕜 := ℝ) hp
      have unique : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
      have ud := unique p hp
      have s : ContDiff ℝ ∞ (P i a) := (sm i).comp (contDiff_const.prodMk contDiff_id)
      rw [fderivWithin_eq_fderiv ud (s.differentiable (by decide) _),
        fderivWithin_eq_fderiv ud ((G.band i).smooth.differentiable (by decide) _)] at eq
      rw [eq]
      exact (G.band i).immersion p hp
  · intro i a _ p hp q hq eq
    exact (G.band i).embedding (bandCoreAndBases_subset_square hp) (bandCoreAndBases_subset_square hq)
      ((spine i a hp).symm.trans (eq.trans (spine i a hq)))
  · intro a _ i j ne
    rw [image_congr (spine i a),image_congr (spine j a)]
    exact (G.disjoint_bands ne).mono (image_mono bandCoreAndBases_subset_square) (image_mono bandCoreAndBases_subset_square)

/-- For coupon-free and annulus-free surfaces with matching band colors and
directions, the common-core comparison gives equality in the colored quotient. -/
theorem ambientIsotopic_of_same_band_cores {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
    (emptyG : G.surface.coupons = 0 ∧ G.surface.annuli = 0)
    (emptyH : H.surface.coupons = 0 ∧ H.surface.annuli = 0)
    (e : Fin G.surface.bands ≃ Fin H.surface.bands)
    (start : ∀ i, (G.surface.band i).start = (H.surface.band (e i)).start)
    (color : ∀ i, G.bandColor i = H.bandColor (e i))
    (core : ∀ i z, z ∈ Icc (0:ℝ) 1 → (G.surface.band i).param (1/2,z) = (H.surface.band (e i)).param (1/2,z))
    (framingG : ∀ i z, z ∈ Icc (0:ℝ) 1 → 0 < projectedJacobian (G.surface.band i).param (1/2,z))
    (framingH : ∀ i z, z ∈ Icc (0:ℝ) 1 → 0 < projectedJacobian (H.surface.band i).param (1/2,z))
    {δ : ℝ} (pos : 0 < δ) (ends : ∀ i p, p ∈ unitSquare → p.2 ∉ Icc δ (1-δ) →
      (G.surface.band i).param p = (H.surface.band (e i)).param p) : AmbientIsotopic G H := by
  let : IsEmpty (Fin G.surface.coupons) := emptyG.1 ▸ Fin.isEmpty
  let : IsEmpty (Fin H.surface.coupons) := emptyH.1 ▸ Fin.isEmpty
  obtain ⟨I,_,move⟩ := exists_isotopy_of_same_band_cores G.surface H.surface e (by simp)
    core framingG framingH pos ends
  exact ambientIsotopic_of_band_charts emptyG emptyH I e move start color

end Turaev94.RibbonGraphs
