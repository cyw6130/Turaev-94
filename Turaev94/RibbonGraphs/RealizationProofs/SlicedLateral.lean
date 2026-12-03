/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedPlacement
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Core points and tangents under a lateral placement

A lateral shear acts on the picture tangent by adding its height derivative
times the vertical velocity to the horizontal velocity. This preserves
blackboard framing, height critical points, and the comparison of crossing
slopes at a common height, including at the angular cut of an annulus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection
open scoped ContDiff

noncomputable section

theorem SmoothPatch.isBlackboard_shear {B : SmoothPatch} (h : B.IsBlackboard)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : (B.shear ha).IsBlackboard := by
  intro p hp
  change 0 < pictureArea (picture (fderiv ℝ (lateralShift a ∘ B.param) p (1,0)))
    (picture (fderiv ℝ (lateralShift a ∘ B.param) p (0,1)))
  rw [fderiv_comp p ((contDiff_lateralShift ha).differentiable (by decide) _) (B.smooth.differentiable (by decide) _),
    lateralShift_fderiv ha]
  simp only [ContinuousLinearMap.comp_apply,shearLinear_apply,picture,pictureArea]
  have he := h p hp
  dsimp only [picture,pictureArea] at he
  linarith only [he]

theorem RibbonSurface.smooth_projectedCore (G : RibbonSurface k l) (r : G.Strand) :
    ContDiff ℝ ∞ (G.projectedCore r) := by
  have smoothPic : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  cases r with
  | inl i => exact smoothPic.comp ((G.band i).smooth.comp (contDiff_const.prodMk contDiff_id))
  | inr i => exact smoothPic.comp ((G.annulus i).smooth.comp (contDiff_id.prodMk contDiff_const))

private theorem deriv_eq_of_eqOn_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (he : EqOn f g (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc 0 1) : deriv f t = deriv g t := by
  have hu := uniqueDiffOn_Icc_zero_one t ht
  simpa only [(hf t).derivWithin hu,(hg t).derivWithin hu] using derivWithin_congr he (he ht)

private theorem core_mem_Icc {G : RibbonSurface k l} (p : G.CorePoint) : p.2.val ∈ Icc 0 1 := by
  obtain ⟨i|i,t⟩ := p
  · exact t.property
  · exact ⟨t.property.1,t.property.2.le⟩

namespace RibbonSurface

variable {G : RibbonSurface k l} {J : RibbonSurface m n}

/-- Map a strand index along maps of the two piece families. -/
def mapStrand (i : Fin G.bands → Fin J.bands) (j : Fin G.annuli → Fin J.annuli) (r : G.Strand) : J.Strand :=
  r.map i j

def mapCorePoint (i : Fin G.bands → Fin J.bands) (j : Fin G.annuli → Fin J.annuli) :
    G.CorePoint → J.CorePoint
  | ⟨.inl b,t⟩ => ⟨.inl (i b),t⟩
  | ⟨.inr a,t⟩ => ⟨.inr (j a),t⟩

theorem mapCorePoint_injective {i : Fin G.bands → Fin J.bands} {j : Fin G.annuli → Fin J.annuli}
    (hi : Function.Injective i) (hj : Function.Injective j) : Function.Injective (mapCorePoint i j) := by
  rintro ⟨b|a,t⟩ ⟨b'|a',u⟩ h
  all_goals have h₁ := congrArg Sigma.fst h
  · obtain rfl := hi (Sum.inl.inj h₁)
    obtain rfl : t = u := Subtype.ext (congrArg (fun p : J.CorePoint ↦ p.2.val) h)
    rfl
  · contradiction
  · contradiction
  · obtain rfl := hj (Sum.inr.inj h₁)
    obtain rfl : t = u := Subtype.ext (congrArg (fun p : J.CorePoint ↦ p.2.val) h)
    rfl

end RibbonSurface

namespace LateralInclusion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {J : ColoredRibbonSurface C u v}
    {a : ℝ → ℝ} {i : Fin G.surface.bands → Fin J.surface.bands} {j : Fin G.surface.annuli → Fin J.surface.annuli}
    {k : Fin G.surface.coupons → Fin J.surface.coupons} (I : LateralInclusion G J a i j k)

open RibbonSurface

include I

theorem coreCurve (r : G.surface.Strand) {t : ℝ} (ht : t ∈ Icc 0 1) :
    J.surface.coreCurve (mapStrand i j r) t = lateralShift a (G.surface.coreCurve r t) := by
  cases r with
  | inl b => exact I.band b (1/2,t) ⟨by norm_num,ht⟩
  | inr b => exact I.annulus b (t,1/2) ⟨ht,by norm_num⟩

theorem location (p : G.surface.CorePoint) :
    J.surface.location (mapCorePoint i j p) =
      ((G.surface.location p).1+a (G.surface.location p).2,(G.surface.location p).2) := by
  have he := congrArg picture (I.coreCurve p.1 (core_mem_Icc p))
  obtain ⟨b|b,t⟩ := p <;> exact he

theorem depthCoord (p : G.surface.CorePoint) :
    J.surface.depthCoord (mapCorePoint i j p) = G.surface.depthCoord p := by
  have he := congrArg (fun x : Space ↦ x.2.1) (I.coreCurve p.1 (core_mem_Icc p))
  obtain ⟨b|b,t⟩ := p <;> exact he

theorem tangent (ha : ContDiff ℝ ∞ a) (p : G.surface.CorePoint) :
    J.surface.tangent (mapCorePoint i j p) =
      ((G.surface.tangent p).1+deriv a (G.surface.location p).2*(G.surface.tangent p).2,
        (G.surface.tangent p).2) := by
  let r := p.1
  let f := G.surface.projectedCore r
  let g (z : ℝ) := ((f z).1 + a (f z).2,(f z).2)
  have hf := G.surface.smooth_projectedCore r
  have hf' := (hf.differentiable (by decide) p.2.val).hasDerivAt
  have hh : ContDiff ℝ ∞ g := (hf.fst.add (ha.comp hf.snd)).prodMk hf.snd
  have he : EqOn (J.surface.projectedCore (mapStrand i j r)) g (Icc 0 1) :=
    fun _ hz ↦ congrArg picture (I.coreCurve r hz)
  have h := deriv_eq_of_eqOn_unit ((J.surface.smooth_projectedCore _).differentiable (by decide))
    (hh.differentiable (by decide)) he (core_mem_Icc p)
  have hz := ((ha.differentiable (by decide) (f p.2.val).2).hasDerivAt).comp p.2.val hf'.snd
  have ht : deriv g p.2.val = _ := (HasDerivAt.prodMk (HasDerivAt.add hf'.fst hz) hf'.snd).deriv
  have hd := h.trans ht
  obtain ⟨b|b,t⟩ := p <;> exact hd

theorem overcrossing_iff (p q : G.surface.CorePoint) :
    J.surface.Overcrossing (mapCorePoint i j p) (mapCorePoint i j q) ↔ G.surface.Overcrossing p q := by
  simp only [Overcrossing,I.location,I.depthCoord,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h,z⟩,hd⟩
    rw [z,add_left_inj] at h
    exact ⟨Prod.ext h z,hd⟩
  · rintro ⟨h,hd⟩
    rw [h]
    exact ⟨⟨rfl,rfl⟩,hd⟩

theorem tangent_area (ha : ContDiff ℝ ∞ a) (p q : G.surface.CorePoint)
    (h : (G.surface.location p).2 = (G.surface.location q).2) :
    pictureArea (J.surface.tangent (mapCorePoint i j p)) (J.surface.tangent (mapCorePoint i j q)) =
      pictureArea (G.surface.tangent p) (G.surface.tangent q) := by
  rw [I.tangent ha,I.tangent ha]
  dsimp [pictureArea]
  rw [h]
  ring

theorem regularColor_eq (ha : ContDiff ℝ ∞ a) (p : G.surface.CorePoint) (h : (G.surface.tangent p).2 ≠ 0) :
    regularColor J (mapCorePoint i j p) (by rw [I.tangent ha]; exact h) = regularColor G p h := by
  have hd : J.surface.direction (mapCorePoint i j p).1 = G.surface.direction p.1 := by
    obtain ⟨b|b,t⟩ := p
    · change (if (J.surface.band (i b)).start = .bottom then _ else _) = _
      rw [I.start]; rfl
    · change (if (J.surface.annulus (j b)).increasing then _ else _) = _
      rw [I.direction]; rfl
  have hc : StandardProjection.strandColor J (mapCorePoint i j p).1 = StandardProjection.strandColor G p.1 := by
    obtain ⟨b|b,t⟩ := p
    · exact I.band_color b
    · exact I.annulus_color b
  simp only [regularColor,I.tangent ha,hd,hc]

end LateralInclusion

end

end Turaev94.RibbonGraphs
