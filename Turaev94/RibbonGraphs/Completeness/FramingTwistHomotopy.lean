/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.FramingAngle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Vanishing temporal winding with a positive material framing

One material point whose framing stays in the right half-plane suffices.
Restrict the localized framing homotopy to that point and lift the homotopy.
Its two fixed ends force the localized integral correction to vanish on the
whole strand, including at the seam of an annulus.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Real

private theorem lift_end_eq {H : C(unitInterval × unitInterval, Circle)} (f g : C(unitInterval, ℝ))
    (start : ∀ t, H (0,t) = Circle.exp (f t)) (finish : ∀ t, H (1,t) = Circle.exp (g t))
    (fixed : ∀ u, H (u,0) = H (0,0) ∧ H (u,1) = H (0,1)) (base : f 0 = g 0) :
    f 1 = g 1 := by
  let L := Circle.isCoveringMap_exp.liftHomotopy H f start
  have lift (p) : Circle.exp (L p) = H p :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f start) p
  have first (t) : L (0,t) = f t := Circle.isCoveringMap_exp.liftHomotopy_zero H f start t
  have ends (t : unitInterval) (ht : t = 0 ∨ t = 1) (u : unitInterval) : L (u,t) = f t := by
    apply congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const)) (continuous_const (y := f t))
      ?_ (0 : unitInterval) (first t)) u
    ext1 v
    have h : H (v,t) = H (0,t) := by
      rcases ht with rfl | rfl
      · exact (fixed v).1
      · exact (fixed v).2
    exact (lift (v,t)).trans (h.trans (start t))
  have target := Circle.isCoveringMap_exp.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) g.continuous
    (funext fun t ↦ (lift (1,t)).trans (finish t)) (0 : unitInterval) ((ends 0 (.inl rfl) 1).trans base)
  exact (ends 1 (.inr rfl) 1).symm.trans (congrFun target 1)

/-- Straighten the framing phase to the interpolation of the two actual
blackboard arguments with zero integral correction, relative to both ends. -/
theorem exists_framing_homotopy_of_positive_fiber {k l : ℕ} (G : RibbonSurface k l)
    (I : AmbientIsotopy) (r : G.Strand) (reg : ∀ q, G.materialPictureTangent I r q ≠ 0)
    (initial : (G.strandPatch r).IsBlackboard)
    (terminal : (I.mapPatch (G.strandPatch r) (G.strandPatch_support_subset_slab r)).IsBlackboard)
    (s : unitInterval) (pos : ∀ t, 0 < (G.framingCoefficient I r (t,s)).re) :
    let φ q := G.framingPhase I r q (reg q)
    let β (q : unitInterval × unitInterval) :=
      (1-q.1.val) * (φ (0,q.2) : ℂ).arg + q.1.val * (φ (1,q.2) : ℂ).arg
    ∃ H : C(unitInterval × (unitInterval × unitInterval), Circle),
      (∀ q, H (0,q) = φ q) ∧ (∀ u z, H (u,(0,z)) = φ (0,z) ∧ H (u,(1,z)) = φ (1,z)) ∧
      (∀ q, H (1,q) = Circle.exp (β q)) ∧
      ∀ i : Fin G.annuli, r = .inr i → ∀ u t, H (u,(t,0)) = H (u,(t,1)) := by
  intro φ β
  obtain ⟨H,n,start,ends,last,_,seam⟩ := G.exists_localized_framing_homotopy I r reg initial terminal
    (a := 0) (b := 1) le_rfl zero_lt_one le_rfl
  let M : C(unitInterval × unitInterval, Circle) := ⟨fun x ↦ H (x.1,(x.2,s)),
    H.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
  let f (t : unitInterval) := (φ (t,s) : ℂ).arg
  have cf : Continuous f := by
    have c : Continuous (fun t : unitInterval ↦ (φ (t,s) : ℂ)) := by
      have cm : Continuous (fun t : unitInterval ↦ (M (0,t) : ℂ)) :=
        continuous_subtype_val.comp (M.continuous.comp (continuous_const.prodMk continuous_id))
      exact cm.congr (fun t ↦ congrArg (fun z : Circle ↦ (z : ℂ)) (start (t,s)))
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.continuousAt_arg _).comp c.continuousAt
    left
    change 0 < ((‖G.framingCoefficient I r (t,s)‖ : ℂ)⁻¹ * _).re
    rw [← Complex.ofReal_inv,Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (G.framingCoefficient_ne_zero I r _ (reg _)))) (pos t)
  let g (t : unitInterval) := (1-t.val)*f 0 + t.val*f 1 + (n : ℝ)*(2*π)*Real.smoothTransition t.val
  have cg : Continuous g := (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).add
      (continuous_const.mul (Real.smoothTransition.continuous.comp continuous_subtype_val))
  have eq := lift_end_eq (H := M) ⟨f,cf⟩ ⟨g,cg⟩
    (fun t ↦ (start (t,s)).trans (Circle.exp_arg _).symm)
    (fun t ↦ by simpa [M,g,f,β,φ] using last (t,s))
    (fun u ↦ ⟨((ends u s).1.trans (start (0,s)).symm),((ends u s).2.trans (start (1,s)).symm)⟩)
    (by simp [g])
  have van : (n : ℝ)*(2*π) = 0 := by simpa [g] using eq.symm
  refine ⟨H,start,ends,fun q ↦ ?_,seam⟩
  simpa only [van,zero_mul,add_zero] using last q

end Turaev94.RibbonGraphs.RibbonSurface
