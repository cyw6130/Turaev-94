/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainEdges
public import Turaev94.RibbonGraphs.CategoryProofs.ChainCollar
import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Normalizing the charts of embedded bands

The edge-preserving changes of parameters preserve the bases, directed side,
and oriented patch. For gluing, the smooth extension outside the square may
be chosen to agree on an entire open strip with the same affine collar chart.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

/-- Reparametrize a band without changing the designation of its starting base. -/
noncomputable def Band.reparam (B : Band) (f : BandReparam) : Band :=
  ⟨B.toRectangle.reparam f.toSquareReparam,B.start⟩

theorem Band.reparam_base (B : Band) (f : BandReparam) (e : Base) :
    (B.reparam f).base e = B.base e := by
  have image (P : SmoothPatch) : P.base e = P.param '' (Icc (0:ℝ) 1 ×ˢ {e.coordinate}) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨(x,e.coordinate),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨hx,rfl⟩,rfl⟩; exact ⟨_,hx,rfl⟩
  rw [image,image]
  change (B.param ∘ f.toFun) '' _ = _
  rw [image_comp,f.base_image]

theorem Band.reparam_directedSide (B : Band) (f : BandReparam) :
    (B.reparam f).directedSide = B.directedSide := by
  let e := if B.start = .bottom then Base.top else .bottom
  have side (P : Band) (h : P.start = B.start) :
      P.directedSide = P.param '' ({e.coordinate} ×ˢ Icc (0:ℝ) 1) := by
    have eq : (if P.start = .bottom then (1:ℝ) else 0) = e.coordinate := by
      rw [h]; cases hs : B.start <;> simp [e,hs,Base.coordinate]
    unfold directedSide
    rw [eq]
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨(e.coordinate,t),⟨rfl,ht⟩,rfl⟩
    · rintro ⟨⟨x,t⟩,⟨rfl,ht⟩,rfl⟩; exact ⟨_,ht,rfl⟩
  rw [side (B.reparam f) rfl,side B rfl]
  change (B.param ∘ f.toFun) '' _ = _
  rw [image_comp,f.side_image]

/-- Change only the extension of the chart outside the parameter square. -/
noncomputable def Band.extendParam (B : Band) (f : ℝ × ℝ → Space) (hf : ContDiff ℝ ∞ f)
    (he : EqOn f B.param unitSquare) : Band where
  param := f
  smooth := hf
  immersion p hp := by
    have hu : UniqueDiffWithinAt ℝ unitSquare p :=
      (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
    have hd := fderivWithin_congr' (𝕜 := ℝ) he hp
    rw [fderivWithin_eq_fderiv hu (hf.differentiable (by decide) p),
      fderivWithin_eq_fderiv hu (B.smooth.differentiable (by decide) p)] at hd
    exact hd ▸ B.immersion p hp
  embedding := fun _ hp _ hq eq ↦ B.embedding hp hq ((he hp).symm.trans (eq.trans (he hq)))
  start := B.start

theorem Band.directedSide_eq_of_eqOn {B D : Band} (he : EqOn B.param D.param unitSquare)
    (hs : B.start = D.start) : B.directedSide = D.directedSide := by
  unfold directedSide
  rw [hs]
  apply image_congr
  intro x hx
  apply he
  exact ⟨by split <;> norm_num,hx⟩

/-- If a band has affine collar values on its closed square, choose its extension
so that the same formula holds at all widths on an open strip about that base.
The extension agrees with the old chart everywhere beyond half the band. -/
theorem Band.exists_collar_extension (B : Band) (a : Base) (f : ℝ × ℝ → Space)
    (hf : ContDiff ℝ ∞ f) {d : ℝ} (hd : 0 < d)
    (he : ∀ p ∈ unitSquare, a.atDistance p.2 ≤ d → B.param p = f p) :
    ∃ (D : Band) (δ : ℝ), 0 < δ ∧ D.start = B.start ∧ EqOn D.param B.param unitSquare ∧
      (∀ p : ℝ × ℝ, a.atDistance p.2 < δ → D.param p = f p) ∧
      ∀ p : ℝ × ℝ, 1/2 ≤ a.atDistance p.2 → D.param p = B.param p := by
  let δ := min (d/3) (1/8)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have h₁ : δ ≤ d/3 := min_le_left ..
  have h₂ : δ ≤ 1/8 := min_le_right ..
  let w (p : ℝ × ℝ) := Real.smoothTransition ((a.atDistance p.2-δ)/δ)
  have hw : ContDiff ℝ ∞ w := by dsimp [w,Base.atDistance]; fun_prop
  let F (p : ℝ × ℝ) := f p + w p • (B.param p-f p)
  have hF : ContDiff ℝ ∞ F := hf.add (hw.smul (B.smooth.sub hf))
  have hi (p : ℝ × ℝ) (hp : 2*δ ≤ a.atDistance p.2) : w p = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))
  have eq (p : ℝ × ℝ) (hp : p ∈ unitSquare) : F p = B.param p := by
    by_cases h : a.atDistance p.2 ≤ d
    · simp [F,he p hp h]
    · simp [F,hi p (by linarith)]
  refine ⟨B.extendParam F hF (fun x hx ↦ eq x hx),δ,hδ,rfl,fun p hp ↦ eq p hp,?_,?_⟩
  · intro p hp
    have wz : w p = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp.le) hδ.le)
    change F p = f p
    simp [F,wz]
  · intro p hp
    change F p = B.param p
    simp [F,hi p (by linarith)]

end Turaev94.RibbonGraphs
