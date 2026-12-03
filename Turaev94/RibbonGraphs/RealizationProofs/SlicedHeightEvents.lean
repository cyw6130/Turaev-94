/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightProjection

/-!
# Events of a diagram under an increasing change of height

Event occurrence and both extent endpoints are transported by the height map.
At a critical point the second derivative of the new height is the old second
derivative multiplied by the positive speed of the height change.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift.Deformation

open Set CategoryTheory StandardProjection
open scoped ContDiff Topology

noncomputable section

variable (I : Deformation)
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- Event parameters in the two presentations correspond before testing occurrence. -/
def events : Event G ≃ Event (I.graph G) where
  toFun
    | .crossing p q => .crossing (I.points G p) (I.points G q)
    | .minimum p => .minimum (I.points G p)
    | .maximum p => .maximum (I.points G p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((I.points G).symm p) ((I.points G).symm q)
    | .minimum p => .minimum ((I.points G).symm p)
    | .maximum p => .maximum ((I.points G).symm p)
    | .coupon q => .coupon q
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

theorem event_occurs (e : Event G) : (I.events G e).Occurs ↔ e.Occurs := by
  cases e with
  | coupon => rfl
  | crossing p q => exact I.overcrossing_iff G p q
  | minimum p | maximum p =>
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr (I.interior G p)
    first | change IsLocalMin ((I.graph G).surface.heightFunction p.1) p.2.val ↔ _
          | change IsLocalMax ((I.graph G).surface.heightFunction p.1) p.2.val ↔ _
    rw [I.heightFunction]
    constructor
    · intro h
      exact Filter.Eventually.mono h fun _ he ↦ I.strictMono.le_iff_le.mp he
    · intro h
      exact h.comp_mono I.strictMono.monotone

variable (D : StandardProjection G)

theorem event_lower (e : Event G) : (I.events G e).lower (I.projection G D) = I.heightMap (e.lower D) := by
  cases e <;> first | rfl | exact congrArg Prod.snd (I.location G _)

theorem event_upper (e : Event G) : (I.events G e).upper (I.projection G D) = I.heightMap (e.upper D) := by
  cases e <;> first | rfl | exact congrArg Prod.snd (I.location G _)

theorem event_left (e : Event G) : (I.events G e).left (I.projection G D) = e.left D := by
  have hx (p : G.surface.CorePoint) := congrArg Prod.fst (I.location G p)
  cases e <;> first | rfl | exact hx _

theorem event_right (e : Event G) : (I.events G e).right (I.projection G D) = e.right D := by
  have hx (p : G.surface.CorePoint) := congrArg Prod.fst (I.location G p)
  cases e <;> first | rfl | exact hx _

private theorem second_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : ℝ} (hx : deriv f x = 0) :
    deriv (deriv (I.heightMap ∘ f)) x = deriv I.heightMap (f x) * deriv (deriv f) x := by
  have h (t : ℝ) := ((I.smooth_heightMap.differentiable (by decide) (f t)).hasDerivAt.comp t
    (hf.differentiable (by decide) t).hasDerivAt).deriv
  rw [show deriv (I.heightMap ∘ f) = (deriv I.heightMap ∘ f) * deriv f from funext h]
  have hd := ((contDiff_infty_iff_deriv.mp I.smooth_heightMap).2.comp hf).differentiable (by decide) x
  have he := (contDiff_infty_iff_deriv.mp hf).2.differentiable (by decide) x
  rw [(hd.hasDerivAt.mul he.hasDerivAt).deriv,hx,mul_zero,zero_add]
  rfl

theorem generic (h : D.IsGeneric) : (I.projection G D).IsGeneric where
  finite := by
    apply (h.finite.image (I.events G)).subset
    intro e he
    obtain ⟨e,rfl⟩ := (I.events G).surjective e
    exact ⟨e,(I.event_occurs G e).mp he,rfl⟩
  isolated e f he hf hn := by
    obtain ⟨e,rfl⟩ := (I.events G).surjective e
    obtain ⟨f,rfl⟩ := (I.events G).surjective f
    simp only [I.event_upper,I.event_lower,I.strictMono.lt_iff_lt]
    exact h.isolated e f ((I.event_occurs G e).mp he) ((I.event_occurs G f).mp hf)
      (fun eq ↦ hn (congrArg (I.events G) eq))
  critical_extremum p hp := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    rw [I.tangent] at hp
    exact (h.critical_extremum p ((mul_eq_zero.mp hp).resolve_left (I.speed _).ne')).imp
      (I.event_occurs G (.minimum p)).mpr (I.event_occurs G (.maximum p)).mpr
  min_nondegenerate p hp := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    have hm := (I.event_occurs G (.minimum p)).mp hp
    change 0 < deriv (deriv ((I.graph G).surface.heightFunction p.1)) p.2.val
    rw [I.heightFunction,I.second_deriv (f := G.surface.heightFunction p.1) (G.surface.smooth_projectedCore p.1).snd hm.2.deriv_eq_zero]
    exact mul_pos (I.speed _) (h.min_nondegenerate p hm)
  max_nondegenerate p hp := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    have hm := (I.event_occurs G (.maximum p)).mp hp
    change deriv (deriv ((I.graph G).surface.heightFunction p.1)) p.2.val < 0
    rw [I.heightFunction,I.second_deriv (f := G.surface.heightFunction p.1) (G.surface.smooth_projectedCore p.1).snd hm.2.deriv_eq_zero]
    exact mul_neg_of_pos_of_neg (I.speed _) (h.max_nondegenerate p hm)

end

end Turaev94.RibbonGraphs.HeightShift.Deformation
