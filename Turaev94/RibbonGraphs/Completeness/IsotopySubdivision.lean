/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardTransport
import Mathlib.Tactic.Linarith

/-!
# Subdivision of a smooth deformation on a compact ribbon surface

One time mesh works simultaneously for all points on all pieces of the graph.
On each subinterval, the relative diffeomorphism moves each point by less
than the prescribed tolerance and its spatial differential stays that close
to the identity in operator norm. Disjoint compact parts remain uniformly
separated throughout the deformation.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set

noncomputable section

variable (I : AmbientIsotopy)

/-- The endpoint takes the surface at time `t` to the surface at time `u`. -/
def betweenTimes (t u : ℝ) (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) : AmbientIsotopy :=
  (I.atTime t ht).symm.trans (I.atTime u hu)

theorem betweenTimes_endpoint (t u ht hu) (p : Space) :
    (I.betweenTimes t u ht hu).endpoint p = I.timeMap u (I.symm.timeMap t p) := by
  change I.forward (u*1,I.backward (t*1,p)) = I.forward (u,I.backward (t,p))
  rw [mul_one,mul_one]

theorem betweenTimes_image_point (t u ht hu) {p : Space} (hp : p ∈ slab) :
    (I.betweenTimes t u ht hu).endpoint (I.timeMap t p) = I.timeMap u p := by
  rw [betweenTimes_endpoint]
  exact congrArg _ (I.left_inv t ht p hp)

theorem continuous_spatial_derivative :
    Continuous (fun q : ℝ × Space ↦ fderiv ℝ (I.timeMap q.1) q.2) := by
  let incl := ContinuousLinearMap.inr ℝ ℝ Space
  have he (q : ℝ × Space) : fderiv ℝ (I.timeMap q.1) q.2 = (fderiv ℝ I.forward q).comp incl :=
    ContinuousLinearMap.ext (I.fderiv_timeMap_apply q.1 q.2)
  simp only [he]
  exact (I.smooth.continuous_fderiv (by decide)).clm_comp continuous_const

/-- The relative spatial derivative at the moving point that starts at `p`. -/
def relativeDerivative (t u : ℝ) (p : Space) : Space →L[ℝ] Space :=
  (fderiv ℝ (I.timeMap u) p).comp (fderiv ℝ (I.symm.timeMap t) (I.timeMap t p))

theorem betweenTimes_fderiv (t u ht hu) {p : Space} (hp : p ∈ slab) :
    fderiv ℝ (I.betweenTimes t u ht hu).endpoint (I.timeMap t p) = I.relativeDerivative t u p := by
  rw [show (I.betweenTimes t u ht hu).endpoint = I.timeMap u ∘ I.symm.timeMap t from
      funext (I.betweenTimes_endpoint t u ht hu),
    fderiv_comp _ ((I.contDiff_timeMap u).differentiable (by decide) _)
      ((I.symm.contDiff_timeMap t).differentiable (by decide) _)]
  change (fderiv ℝ (I.timeMap u) (I.backward (t,I.forward (t,p)))).comp _ = _
  rw [I.left_inv t ht p hp]
  rfl

theorem relativeDerivative_self {t : ℝ} (ht : t ∈ Icc 0 1) {p : Space} (hp : p ∈ slab) :
    I.relativeDerivative t t p = ContinuousLinearMap.id ℝ Space := by
  let q := I.timeMap t p
  have hq : q ∈ slab := I.maps_slab t ht hp
  have he : EqOn (I.timeMap t ∘ I.symm.timeMap t) id slab := fun x hx ↦ I.right_inv t ht x hx
  have hd := fderivWithin_congr' (𝕜 := ℝ) he hq
  have hf := (I.contDiff_timeMap t).differentiable (by decide)
  have hg := (I.symm.contDiff_timeMap t).differentiable (by decide)
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_slab q hq) ((hf.comp hg) q),
    fderivWithin_eq_fderiv (uniqueDiffOn_slab q hq) differentiableAt_id, fderiv_id,
    fderiv_comp q (hf _) (hg q)] at hd
  have inv : I.symm.timeMap t q = p := I.left_inv t ht p hp
  rwa [inv] at hd

/-- Positive uniform clearance in space for disjoint compact pieces at every common time. -/
theorem exists_separation {A B : Set Space} (ha : IsCompact A) (hb : IsCompact B)
    (hA : A ⊆ slab) (hB : B ⊆ slab) (h : Disjoint A B) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ A, ∀ q ∈ B,
      δ ≤ dist (I.timeMap t p) (I.timeMap t q) := by
  let d (x : ℝ × Space × Space) := dist (I.forward (x.1,x.2.1)) (I.forward (x.1,x.2.2))
  have hc : Continuous d := (I.smooth.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).dist
    (I.smooth.continuous.comp (continuous_fst.prodMk continuous_snd.snd))
  obtain ⟨δ,hd,hl⟩ := (isCompact_Icc.prod (ha.prod hb)).exists_forall_le' hc.continuousOn
    (a := (0 : ℝ)) (by
      rintro ⟨t,p,q⟩ ⟨ht,hp,hq⟩
      apply dist_pos.mpr
      intro he
      have eq := (I.left_inv t ht p (hA hp)).symm.trans
        ((congrArg (fun x ↦ I.backward (t,x)) he).trans (I.left_inv t ht q (hB hq)))
      exact disjoint_left.mp h (eq ▸ hp) hq)
  exact ⟨δ,hd,fun t ht p hp q hq ↦ hl (t,p,q) ⟨ht,hp,hq⟩⟩

/-- On each of the `N` equal time intervals the relative change is uniformly small
in position and spatial derivative on the full support of the graph. -/
theorem exists_subdivision (G : RibbonSurface k l) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : Fin N, ∀ t ∈ Icc ((i.val : ℝ)/N) ((i.val+1 : ℝ)/N),
      ∀ u ∈ Icc ((i.val : ℝ)/N) ((i.val+1 : ℝ)/N), ∀ p ∈ G.support,
        dist (I.timeMap u p) (I.timeMap t p) < ε ∧
        ‖I.relativeDerivative t u p - ContinuousLinearMap.id ℝ Space‖ < ε := by
  let F (x : ℝ × ℝ × Space) := (I.timeMap x.1 x.2.2, I.relativeDerivative x.2.1 x.1 x.2.2)
  have uPoint : Continuous fun x : ℝ × ℝ × Space ↦ (x.1,x.2.2) :=
    continuous_fst.prodMk continuous_snd.snd
  have tPoint : Continuous fun x : ℝ × ℝ × Space ↦ (x.2.1,x.2.2) := continuous_snd
  have hc : Continuous F := (I.smooth.continuous.comp uPoint).prodMk
    ((I.continuous_spatial_derivative.comp uPoint).clm_comp
      (I.symm.continuous_spatial_derivative.comp (continuous_snd.fst.prodMk
        (I.smooth.continuous.comp tPoint))))
  have compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ G.support)) := isCompact_Icc.prod (isCompact_Icc.prod G.isCompact)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro i t ht u hmem p hp
  have hN : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hi : (i.val : ℝ)+1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
  have inside {v : ℝ} (hv : v ∈ Icc ((i.val : ℝ)/(n+1 : ℕ)) ((i.val+1 : ℝ)/(n+1 : ℕ))) :
      v ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_nonneg (by positivity) hN.le).trans hv.1, hv.2.trans ((div_le_one hN).mpr hi)⟩
  have hdist : dist u t ≤ 1/((n+1 : ℕ) : ℝ) := by
    rw [Real.dist_eq,abs_le]
    rw [add_div] at ht hmem
    constructor <;> linarith only [ht.1,ht.2,hmem.1,hmem.2]
  have bound := hu (u,t,p) ⟨inside hmem,inside ht,hp⟩ (t,t,p) ⟨inside ht,inside ht,hp⟩
    (by rw [dist_prod_same_right]; exact hdist.trans_lt (by exact_mod_cast hn))
  change max (dist (I.timeMap u p) (I.timeMap t p))
    (dist (I.relativeDerivative t u p) (I.relativeDerivative t t p)) < ε at bound
  rw [max_lt_iff,I.relativeDerivative_self (inside ht) (G.in_slab p hp)] at bound
  exact ⟨bound.1,by simpa only [dist_eq_norm] using bound.2⟩

end

end Turaev94.RibbonGraphs.AmbientIsotopy
