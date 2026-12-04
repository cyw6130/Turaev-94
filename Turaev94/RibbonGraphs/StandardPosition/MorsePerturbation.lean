/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CriticalLocus
public import Turaev94.RibbonGraphs.StandardPosition.RelativePerturbation
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Turaev94.RibbonGraphs.ProjectionProofs.RegularParameters

/-!
# Relative Morse perturbation of the core heights

The height displacement is linear in two coefficients. Its two horizontal
coordinate functions are cut off away from the coupon columns and the slab
boundary. They agree with the horizontal coordinates near the old critical
locus. Thus at each zero of the perturbed height velocity at least one of the
two variable coefficients has nonzero derivative.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function MeasureTheory CategoryTheory
open scoped ContDiff Topology

private theorem ae_morse_sum (x y z : ℝ → ℝ) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
    ∀ᵐ a : ℝ × ℝ, ∀ t, (deriv z t = 0 → deriv x t ≠ 0 ∨ deriv y t ≠ 0) →
      let f := fun u ↦ z u + a.1*x u + a.2*y u
      deriv f t = 0 → deriv (deriv f) t ≠ 0 := by
  have D {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) := (contDiff_infty_iff_deriv.mp h).2.differentiable (by decide)
  filter_upwards [HeightTilt.ae_simple_zeros _ _ _ (D hz) (D hx) (D hy)] with a ha t regular
  let f u := z u + a.1*x u + a.2*y u
  have eq : deriv f = fun v ↦ deriv z v + a.1*deriv x v + a.2*deriv y v := by
    funext v
    exact ((((hz.differentiable (by decide) v).hasDerivAt.add
      ((hx.differentiable (by decide) v).hasDerivAt.const_mul a.1)).add
      ((hy.differentiable (by decide) v).hasDerivAt.const_mul a.2))).deriv
  change deriv f t = 0 → deriv (deriv f) t ≠ 0
  rw [eq]
  intro crit
  have nonzero : deriv x t ≠ 0 ∨ deriv y t ≠ 0 := by
    by_contra! h
    exact (regular (by simpa only [h.1,h.2,mul_zero,add_zero] using crit)).elim
      (fun n ↦ n h.1) (fun n ↦ n h.2)
  have d := (((D hz t).hasDerivAt.add ((D hx t).hasDerivAt.const_mul a.1)).add
    ((D hy t).hasDerivAt.const_mul a.2)).deriv
  exact fun h ↦ ha t nonzero crit (d.symm.trans h)

namespace ColoredRibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Perturb the height relative to the flat coupon columns to make every
critical point nondegenerate. The isotopy preserves all clean contacts and
all previously blackboard bands and annuli. -/
theorem exists_relative_morse_height (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i) :
    ∃ (I : AmbientIsotopy) (hI : I.FixesCollars), let H := G.moved I hI
      (∀ i, (F i).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      (∀ p i, H.surface.location p ∈ (F i).rectangle ↔ H.surface.AttachedAt p i) ∧
      (∀ b, (G.surface.band b).IsBlackboard → (H.surface.band b).IsBlackboard) ∧
      (∀ j, (G.surface.annulus j).IsBlackboard → (H.surface.annulus j).IsBlackboard) ∧
      ∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 →
        deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0 := by
  classical
  let P := G.surface
  let U := {x : Space | x.2.2 ∈ Ioo (0 : ℝ) 1} ∩
    ⋂ i, {x : Space | picture x ∉ (F i).rectangle}
  have pic : Continuous picture := continuous_fst.prodMk continuous_snd.snd
  have op : IsOpen U := (isOpen_Ioo.preimage continuous_snd.snd).inter
    (isOpen_iInter_of_finite fun _ ↦ (isClosed_Icc.prod isClosed_Icc).isOpen_compl.preimage pic)
  have sub : (fun p : P.CorePoint ↦ P.coreCurve p.1 p.2.val) '' {p | (P.tangent p).2 = 0} ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    have h := P.critical_interior_avoids_frames flat black contacts p hp
    exact ⟨h.2.1,mem_iInter.mpr h.2.2⟩
  obtain ⟨b,hb,compact,inside,plateau⟩ := exists_smooth_plateau P.isCompact_critical_core op sub
  let X (x : Space) := b x * x.1
  let Y (x : Space) := b x * x.2.1
  let f (a : ℝ × ℝ) (v : Space) : Space := (v.1,v.2.1,v.2.2 + a.1*X v + a.2*Y v)
  have sx : ContDiff ℝ ∞ X := hb.mul contDiff_fst
  have sy : ContDiff ℝ ∞ Y := hb.mul contDiff_snd.fst
  have sm : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.fst.prodMk
    (contDiff_snd.snd.fst.prodMk ((contDiff_snd.snd.snd.add
      (contDiff_fst.fst.mul (sx.comp contDiff_snd))).add (contDiff_fst.snd.mul (sy.comp contDiff_snd))))
  have aeM := ae_all_iff.mpr fun r : P.Strand ↦ ae_morse_sum _ _ _
    (sx.comp (P.contDiff_coreCurve r)) (sy.comp (P.contDiff_coreCurve r)) (P.contDiff_coreCurve r).snd.snd
  obtain ⟨a,I,hI,good,eq,forms,cont,bands,rings⟩ := G.exists_relative_perturbation F flat black contacts f sm
    (by funext x; simp [f]) compact (fun x hx ↦ ⟨(inside hx).1,mem_iInter.mp (inside hx).2⟩)
    (fun a x hx ↦ by simp [f,X,Y,image_eq_zero_of_notMem_tsupport hx]) aeM
  refine ⟨I,hI,forms,cont,bands,rings,?_⟩
  let H := G.moved I hI
  intro p hcrit
  let e := P.movedCorePoints I hI
  obtain ⟨v,rfl⟩ := e.surjective p
  let r := v.1
  let u := v.2.val
  let curve := P.coreCurve r
  have reg (dz : deriv (fun t ↦ (curve t).2.2) u = 0) :
      deriv (X ∘ curve) u ≠ 0 ∨ deriv (Y ∘ curve) u ≠ 0 := by
    have ht : (P.tangent v).2 = 0 := (P.deriv_heightFunction v).symm.trans dz
    have germ := (P.contDiff_coreCurve r).continuous.continuousAt.eventually (plateau _ ⟨v,ht,rfl⟩)
    have gx : X ∘ curve =ᶠ[𝓝 u] fun t ↦ (curve t).1 :=
      germ.mono fun t ht ↦ by change b (curve t) * _ = _; rw [ht,one_mul]
    have gy : Y ∘ curve =ᶠ[𝓝 u] fun t ↦ (curve t).2.1 :=
      germ.mono fun t ht ↦ by change b (curve t) * _ = _; rw [ht,one_mul]
    rw [gx.deriv_eq,gy.deriv_eq]
    rcases P.core_velocity_ne_zero v with n | n | n
    · exact Or.inl n
    · exact Or.inr n
    · exact (n dz).elim
  have he : H.surface.heightFunction (e v).1 = fun t ↦ (curve t).2.2 +
      a.1*(X ∘ curve) t + a.2*(Y ∘ curve) t := by
    funext t
    change ((P.moved I hI).coreCurve (e v).1 t).2.2 = _
    have move : (P.moved I hI).coreCurve (e v).1 t = I.endpoint (curve t) := by
      obtain ⟨b | j,u⟩ := v <;> rfl
    rw [move,eq]
    rfl
  have param : (e v).2.val = u := by obtain ⟨b | j,u⟩ := v <;> rfl
  have dz := (H.surface.deriv_heightFunction (e v)).trans hcrit
  rw [he,param] at dz ⊢
  exact good r u reg dz

end ColoredRibbonSurface

end Turaev94.RibbonGraphs
