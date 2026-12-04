/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlSlicing
import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree

/-!
# An isotopy of cores from the straight strand to a single curl

The helicoid has the same parametrized core as the vertical band. The motion
drawing the helicoid therefore gives an isotopy of that straight core, fixed
on its end collars. The two blackboard slicings have different words modulo
the framed relations, as detected by the signed sum of crossings and twists.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

private def signedUnit : CrossingSign → ℤ
  | .pos => 1
  | .neg => -1

private def exponentSum : {a b : List (SignedColor C)} → RibbonWord a b → ℤ
  | _, _, .id _ => 0
  | _, _, .ofGenerator (.x σ _ _) | _, _, .ofGenerator (.z σ _ _)
  | _, _, .ofGenerator (.twist σ _) => signedUnit σ
  | _, _, .ofGenerator (.cup _) | _, _, .ofGenerator (.cap _)
  | _, _, .ofGenerator (.coupon _) => 0
  | _, _, .comp f g | _, _, .tensor f g => exponentSum f + exponentSum g

private theorem exponentSum_cast {a b : List (SignedColor C)} (w : RibbonWord s t)
    (hs : s = a) (ht : t = b) : exponentSum (w.castBoundary hs ht) = exponentSum w := by
  cases hs
  cases ht
  rfl

private theorem exponentSum_relation {v w : RibbonWord s t} (h : FundamentalRelation v w) :
    exponentSum v = exponentSum w := by
  cases h with
  | mixedLeft σ _ _ | mixedRight σ _ _ => cases σ <;> rfl
  | slideTwist σ _ _ => cases σ <;> rfl
  | _ => rfl

private theorem exponentSum_eq {v w : RibbonWord s t} (h : WordEquiv false v w) :
    exponentSum v = exponentSum w := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | comp _ _ h₁ h₂ | tensor _ _ h₁ h₂ => exact congrArg₂ (· + ·) h₁ h₂
  | idComp | compId | tensorId | tensorUnitLeft => simp [exponentSum]
  | assoc => exact add_assoc ..
  | interchange => exact add_add_add_comm ..
  | tensorAssoc => rw [exponentSum_cast]; exact add_assoc ..
  | tensorUnitRight => rw [exponentSum_cast]; exact add_zero _
  | tangle h => exact exponentSum_relation h
  | coupon h _ => cases h

namespace RibbonGraphs.Curl.Drawing

open StandardProjection Set

/-- An ambient isotopy carries the core of the vertical strand to the core of
a single blackboard curl, fixing the material core on both quarter collars at
every time. Their complete slicings give inequivalent framed words. -/
theorem exists_core_isotopy_not_wordEquiv {σ : CrossingSign} (D : Drawing σ) (V : C) :
    let v := verticalSlicing [SignedColor.down V]
    let line := (verticalTangle [SignedColor.down V]).val.surface.coreCurve (.inl (0 : Fin 1))
    ∃ (d : (D.projection V).SlicedProjection) (I : AmbientIsotopy),
      (∀ u ∈ Icc (0:ℝ) 1, I.endpoint (line u) =
        (D.tangle V).val.surface.coreCurve (.inl (0 : Fin 1)) u) ∧
      (∀ τ ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, u ≤ 1/4 ∨ 3/4 ≤ u →
        I.forward (τ, line u) = line u) ∧ ¬ WordEquiv true v.readWord d.readWord := by
  let line := (verticalTangle [SignedColor.down V]).val.surface.coreCurve (.inl (0 : Fin 1))
  have axis (u : ℝ) : line u = (1, 0, u) := by
    change rectangleParam (0 : Fin 1) (1/2,u) = _
    rw [rectangleParam_apply]
    norm_num
  obtain ⟨d,read⟩ := D.exists_slicing V
  refine ⟨d, isotopy (turns σ) D.radius, ?_, ?_, ?_⟩
  · intro u _
    have helix : Twist.param (turns σ) (1/2,u) = line u := by
      rw [axis]
      norm_num [Twist.param, Twist.radius]
    change (isotopy (turns σ) D.radius).endpoint (line u) = _
    rw [← helix]
    exact endpoint_param (turns σ) D.radius (1/2,u)
  · intro τ _ u hu collar
    obtain ⟨hc,hs⟩ := Twist.boundary_angle (turns σ) collar
    change (isotopy (turns σ) D.radius).forward (τ, line u) = line u
    rw [axis]
    simp [isotopy, AmbientIsotopy.trans, tilt, orbitIsotopy, orbit, hc, hs, HeightShift.height_zero hu]
  · intro h
    have eq := exponentSum_eq ((h.false_of_couponFree (by trivial)).trans read)
    change (0:ℤ) = signedUnit σ at eq
    cases σ <;> contradiction

end RibbonGraphs.Curl.Drawing

end Turaev94
