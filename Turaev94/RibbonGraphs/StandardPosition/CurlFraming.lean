/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CurlNeighborhoods
public import Turaev94.RibbonGraphs.StandardPosition.ConcentratedFraming
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection

/-!
# Positive central framing by localized curl exchange

Rotate the material width around the fixed immersed cores to concentrate
the relative winding in the selected intervals. The subsequent curl motion
acts on those same tangent planes. Outside each interval it fixes the germ
of the ribbon, including the whole coupon and its attachment neighborhoods.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory
open scoped ContDiff Topology

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- The velocity of a strand is transported by the endpoint differential. -/
theorem moved_core_velocity (I : AmbientIsotopy) (hi : I.FixesCollars) (i : G.Strand) (t : ℝ) :
    deriv ((G.moved I hi).coreCurve i) t = fderiv ℝ I.endpoint (G.coreCurve i t) (deriv (G.coreCurve i) t) := by
  rw [G.moved_coreCurve]
  exact ((I.differentiable_endpoint _).hasFDerivAt.comp_hasDerivAt t
    ((G.contDiff_coreCurve i).differentiable (by decide) t).hasDerivAt).deriv

private theorem deriv_eq_on_closed_arc {f g : ℝ → Space} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (eq : EqOn f g (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc 0 1) : deriv f t = deriv g t := by
  have d := derivWithin_congr eq (eq ht)
  have ud := uniqueDiffOn_Icc_zero_one t ht
  rwa [(sf.differentiable (by decide) _).derivWithin ud,(sg.differentiable (by decide) _).derivWithin ud] at d

end RibbonSurface

namespace ColoredRibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- On a surface with isolated vertical sites, realize strictly positive
material framing on all band and annulus cores in a single representative. -/
theorem exists_positive_framing_of_vertical_sites (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i)
    (reg : ∀ p, G.surface.tangent p ≠ 0)
    (u : G.surface.Strand → ℝ) (sites : ∀ i, let c := G.surface.coreCurve i (u i)
      u i ∈ Ioo (0 : ℝ) 1 ∧ c.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      (∀ q, picture c ∉ (F q).rectangle) ∧ deriv (G.surface.heightFunction i) (u i) ≠ 0 ∧
      (∀ᶠ t in 𝓝 (u i), G.surface.coreCurve i t = (c.1,c.2.1,G.surface.heightFunction i t)) ∧
      ∀ j t, t ∈ Icc (0 : ℝ) 1 → G.surface.coreCurve j t = c → j = i ∧ t = u i) :
    ∃ (H : ColoredRibbonSurface C s t) (e : Fin G.surface.coupons ≃ Fin H.surface.coupons),
      H.isotopyClass = G.isotopyClass ∧
      (∀ i, (F (e.symm i)).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      (∀ p i, H.surface.location p ∈ (F (e.symm i)).rectangle ↔ H.surface.AttachedAt p i) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → 0 < projectedJacobian (H.surface.strandPatch i).param (H.surface.strandCenter i t) := by
  let P := G.surface
  obtain ⟨n,rotate⟩ := P.exists_concentrated_core_framing reg black
  obtain ⟨v,S,J,A,sv,lo,hi,cp,ins,cpA,safe,off,away,axis⟩ := P.exists_curl_motion F n u sites
  obtain ⟨I,hI,germ,fixed,angle,pos⟩ := rotate v sv lo hi S cp ins
  let H := G.moved I hI
  have fr i := P.coupon_moved_of_fixed_germ I hI i (flat i) (black i) (germ i)
  have eq (i : P.Strand) : EqOn (H.surface.coreCurve i) (P.coreCurve i) (Icc 0 1) := by
    intro t ht
    exact (congrFun (P.moved_coreCurve I hI i) t).trans (fixed i t ht)
  have dt (i : P.Strand) {w} (hw : w ∈ Icc (0 : ℝ) 1) : deriv (H.surface.coreCurve i) w = deriv (P.coreCurve i) w :=
    RibbonSurface.deriv_eq_on_closed_arc (H.surface.contDiff_coreCurve i) (P.contDiff_coreCurve i) (eq i) hw
  have hit (p : H.surface.CorePoint) (q) : H.surface.location p ∈ (F q).rectangle ↔ H.surface.AttachedAt p q := by
    rcases p with ⟨b|j,w⟩
    · have same := congrArg picture (eq (.inl b) w.property)
      exact (Iff.of_eq (congrArg (· ∈ (F q).rectangle) same)).trans (contacts ⟨.inl b,w⟩ q)
    · have same := congrArg picture (eq (.inr j) ⟨w.property.1,w.property.2.le⟩)
      exact (Iff.of_eq (congrArg (· ∈ (F q).rectangle) same)).trans (contacts ⟨.inr j,w⟩ q)
  obtain ⟨hJ,forms,hits⟩ := H.surface.moved_frames_of_support F (fun i ↦ (fr i).1) (fun i ↦ (fr i).2) hit J cpA safe off
  let K := H.moved J hJ
  refine ⟨K,Equiv.refl _,(H.moved_isotopyClass J hJ).trans (G.moved_isotopyClass I hI),forms,hits,?_⟩
  intro i t ht
  let W := H.surface.materialWidth i t
  let T := deriv (P.coreCurve i) t
  let L := fderiv ℝ J.endpoint (P.coreCurve i t)
  have jac : projectedJacobian (K.surface.strandPatch i).param (K.surface.strandCenter i t) =
      pictureArea (picture (L W)) (picture (L T)) := by
    erw [← K.surface.materialWidth_area i t,H.surface.moved_materialWidth J hJ i t,H.surface.moved_core_velocity J hJ i t]
    erw [eq i ht,dt i ht]
  rw [jac]
  by_cases mem : t ∈ S i
  · obtain ⟨a,r,hp,w⟩ := angle i t mem
    exact axis i t mem W a r hp w
  · obtain ⟨plate,stationary⟩ := away i t ht mem
    have hp := pos i t ht plate
    have idL : L = ContinuousLinearMap.id ℝ Space := stationary.fderiv_eq.trans (fderiv_id ..)
    rw [idL]
    change 0 < pictureArea (picture (H.surface.materialWidth i t)) (picture (deriv (P.coreCurve i) t))
    erw [← dt i ht,H.surface.materialWidth_area i t]
    cases i <;> exact hp

end ColoredRibbonSurface

end Turaev94.RibbonGraphs
