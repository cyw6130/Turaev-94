/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.WidthContraction
public import Turaev94.RibbonGraphs.StandardPosition.WidthSupports
public import Turaev94.RibbonGraphs.StandardPosition.PatchMotions
public import Turaev94.RibbonGraphs.StandardPosition.CouponContacts
public import Turaev94.RibbonGraphs.ProjectionProofs.SeamFraming
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Ambient thinning and full-width blackboard framing

A prescribed positive width ratio has the smooth semigroup of fractional
powers. Its chart displacements extend to space and are multiplied by the
disjoint-piece plateaus. Iteration realizes the exact ratios while fixing
neighborhoods of all coupons and both boundary planes.

Orientations along the center lines and the coupon orientations determine
positive widths on whole strips after an ambient contraction. The endpoint
fixes the embedded parametrized cores and the coupon germs simultaneously.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

private noncomputable def widthPower (a r : ℝ) := Real.exp (a * Real.log r)

private theorem widthPower_mem {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Ioc (0 : ℝ) 1) :
    widthPower a r ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos hr.1.le hr.2))⟩

private theorem coreWidth_add (a b r u : ℝ) : coreWidth (widthPower a r) (coreWidth (widthPower b r) u) =
    coreWidth (widthPower (a+b) r) u := by
  simp only [coreWidth,widthPower,add_mul,Real.exp_add]
  ring

namespace RibbonSurface

/-- Thin every band and annulus simultaneously by prescribed smooth positive
ratios. Chart equality holds on the full squares including the annular seam.
The isotopy endpoint fixes collar neighborhoods and coupon germs. -/
theorem exists_ambient_width_contraction {k l : ℕ} (G : RibbonSurface k l)
    (r : Fin G.bands → ℝ → ℝ) (ρ : Fin G.annuli → ℝ) (sm : ∀ i, ContDiff ℝ ∞ (r i))
    (bound : ∀ b t, r b t ∈ Ioc (0 : ℝ) 1) (radial : ∀ j, ρ j ∈ Ioc (0 : ℝ) 1)
    (ends : ∀ b (e : Base), r b =ᶠ[𝓝 e.coordinate] fun _ ↦ 1) :
    ∃ I : AmbientIsotopy, I.FixesCollars ∧
      (∀ q x, x ∈ (G.coupon q).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      (∀ b, EqOn (I.endpoint ∘ (G.band b).param) ((G.band b).param ∘ bandWidthMap (r b)) unitSquare) ∧
      ∀ j, EqOn (I.endpoint ∘ (G.annulus j).param) ((G.annulus j).param ∘ annulusWidthMap (ρ j)) unitSquare := by
  classical
  obtain ⟨β,cs,cp,sub,apart,one,ringOne⟩ := G.exists_width_plateaus r ends
  let φ : G.Strand → ℝ → (ℝ × ℝ) → ℝ × ℝ
    | .inl b,a => bandWidthMap (fun t ↦ widthPower a (r b t))
    | .inr j,a => annulusWidthMap (widthPower a (ρ j))
  have regular (i) : ContDiff ℝ ∞ (uncurry (φ i)) := by
    cases i with
    | inl b =>
      have logR := (sm b).log (fun t ↦ (bound b t).1.ne')
      exact (contDiff_const.add ((Real.contDiff_exp.comp (contDiff_fst.mul
        (logR.comp contDiff_snd.snd))).mul (contDiff_snd.fst.sub contDiff_const))).prodMk contDiff_snd.snd
    | inr j =>
      exact contDiff_snd.fst.prodMk (contDiff_const.add ((Real.contDiff_exp.comp
        (contDiff_fst.mul contDiff_const)).mul (contDiff_snd.snd.sub contDiff_const)))
  have pres (i a) (ha : 0 ≤ a) : MapsTo (φ i a) unitSquare unitSquare := by
    cases i with
    | inl b => exact fun p hp ↦ ⟨coreWidth_mem (widthPower_mem ha (bound b _)) hp.1,hp.2⟩
    | inr j => exact fun p hp ↦ ⟨hp.1,coreWidth_mem (widthPower_mem ha (radial j)) hp.2⟩
  have start (i p) : φ i 0 p = p := by
    cases i <;> simp [φ,bandWidthMap,annulusWidthMap,coreWidth,widthPower]
  have add (i a b p) : φ i a (φ i b p) = φ i (a+b) p := by
    cases i <;> exact Prod.ext (by first | rfl | apply coreWidth_add) (by first | rfl | apply coreWidth_add)
  let h (i : G.Strand) (a : ℝ) (p : ℝ × ℝ) := (G.strandPatch i).param (φ i a p) - (G.strandPatch i).param p
  have hs i : ContDiff ℝ ∞ (uncurry (h i)) :=
    ((G.strandPatch i).smooth.comp (regular i)).sub ((G.strandPatch i).smooth.comp contDiff_snd)
  have extend (i) : ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare, g a ((G.strandPatch i).param p) = h i a p := by
    cases i with
    | inl b => exact (G.band b).exists_smooth_patch_extension _ (hs _)
    | inr j =>
      apply (G.annulus j).exists_smooth_patch_extension _ (hs _)
      intro a ha u hu x
      exact congrArg₂ (· - ·) (by exact (G.annulus j).periodic _ (coreWidth_mem (widthPower_mem ha.1 (radial j)) hu) x)
        (by exact (G.annulus j).periodic _ hu x)
  choose g smooth agree using extend
  let v (i : G.Strand) (a : ℝ) (x : Space) := β i x • g i a x
  have own i a (ha : a ∈ Icc (0 : ℝ) 1) p (hp : p ∈ unitSquare) :
      v i a ((G.strandPatch i).param p) = (G.strandPatch i).param (φ i a p) - (G.strandPatch i).param p := by
    dsimp only [v]
    rw [agree _ _ ha _ hp]
    cases i with
    | inl b =>
      by_cases eq : r b p.2 = 1
      · have fixed : φ (.inl b) a p = p := by simp [φ,bandWidthMap,coreWidth,widthPower,eq]
        simp [h,fixed]
      · exact (one _ _ hp eq) ▸ one_smul ℝ _
    | inr j => exact (ringOne _ _ hp) ▸ one_smul ℝ _
  obtain ⟨I,fix,onP⟩ := AmbientIsotopy.exists_of_patch_semigroups G.strandPatch φ pres start add v
    (fun i ↦ ((cs i).comp contDiff_snd).smul (smooth i)) _ cp (fun i x hx ↦ (sub i x hx).1)
    (fun i a x hx ↦ by simp [v,image_eq_zero_of_notMem_tsupport hx]) apart own
  let K := ⋃ i, tsupport (β i)
  have hk : IsCompact K := isCompact_iUnion cp
  have off (x : Space) (hx : x ∉ K) := fix x (fun i hi ↦ hx (mem_iUnion.mpr ⟨i,hi⟩))
  have hi := AmbientIsotopy.fixesCollars_of_eqOn_compl hk (fun x hx ↦ by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx; exact (sub i x hi).1) (fun x _ ↦ off x)
  refine ⟨I,hi,?_,?_,?_⟩
  · intro q x hx
    have avoid : x ∉ K := fun hx' ↦ (mem_iUnion.mp hx').elim fun i hi ↦ (sub i x hi).2 q hx
    exact mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds avoid) fun y hy ↦ off y hy
  · intro b p hp
    simpa [φ,bandWidthMap,widthPower,Real.exp_log (bound b p.2).1,strandPatch] using onP (.inl b) p hp
  · intro j p hp
    simpa [φ,annulusWidthMap,widthPower,Real.exp_log (radial j).1,strandPatch] using onP (.inr j) p hp

end RibbonSurface

end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

private theorem projectedJacobian_eq_of_param_eq {f g : (ℝ × ℝ) → Space}
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (eq : EqOn f g unitSquare)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) : projectedJacobian f p = projectedJacobian g p := by
  have ud : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have d := fderivWithin_congr' (𝕜 := ℝ) eq hp
  rw [fderivWithin_eq_fderiv (ud _ hp) (sf.differentiable (by decide) _),
    fderivWithin_eq_fderiv (ud _ hp) (sg.differentiable (by decide) _)] at d
  simp only [projectedJacobian,d]

/-- Ambient thinning promotes positivity along the center of each strip to
positivity on all its material, relative to the cores, coupons, and collars. -/
theorem RibbonSurface.exists_blackboard_of_positive_cores {k l : ℕ} (G : RibbonSurface k l)
    (coupons : ∀ q, (G.coupon q).IsBlackboard)
    (bands : ∀ b u, u ∈ Icc (0 : ℝ) 1 → 0 < projectedJacobian (G.band b).param (1/2,u))
    (rings : ∀ j u, u ∈ Icc (0 : ℝ) 1 → 0 < projectedJacobian (G.annulus j).param (u,1/2)) :
    ∃ (I : AmbientIsotopy) (hi : I.FixesCollars),
      (∀ q x, x ∈ (G.coupon q).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      (∀ (i : G.Strand) u, u ∈ Icc (0 : ℝ) 1 → I.endpoint (G.coreCurve i u) = G.coreCurve i u) ∧
      (∀ b, ((G.moved I hi).band b).IsBlackboard) ∧ ∀ j, ((G.moved I hi).annulus j).IsBlackboard := by
  choose r sm bd ends pos using fun b ↦ (G.band b).exists_blackboard_band_width (bands b)
    (G.eventually_band_jacobian_pos_at_ends coupons b)
  choose ρ hr pr using fun j ↦ (G.annulus j).exists_blackboard_annulus_width (rings j)
  obtain ⟨I,hi,fixed,band,ann⟩ := G.exists_ambient_width_contraction r ρ sm bd hr ends
  refine ⟨I,hi,fixed,?_,?_,?_⟩
  · rintro (b|j) u hu
    · simpa [RibbonSurface.coreCurve,bandWidthMap,coreWidth] using band b (show (1/2,u) ∈ unitSquare from ⟨by norm_num,hu⟩)
    · simpa [RibbonSurface.coreCurve,annulusWidthMap,coreWidth] using ann j (show (u,1/2) ∈ unitSquare from ⟨hu,by norm_num⟩)
  · intro b p hp
    change 0 < projectedJacobian (I.endpoint ∘ (G.band b).param) p
    have sw : ContDiff ℝ ∞ (bandWidthMap (r b)) :=
      (contDiff_const.add (((sm b).comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd
    rw [projectedJacobian_eq_of_param_eq (I.contDiff_endpoint.comp (G.band b).smooth)
      ((G.band b).smooth.comp sw) (band b) hp]
    exact pos b p hp
  · intro j p hp
    change 0 < projectedJacobian (I.endpoint ∘ (G.annulus j).param) p
    have sw : ContDiff ℝ ∞ (annulusWidthMap (ρ j)) :=
      contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const)))
    rw [projectedJacobian_eq_of_param_eq (I.contDiff_endpoint.comp (G.annulus j).smooth)
      ((G.annulus j).smooth.comp sw) (ann j) hp]
    exact pr j p hp

end Turaev94.RibbonGraphs
