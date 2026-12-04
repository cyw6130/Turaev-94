/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.FennRourke

/-!
# The strand bundle in the Fenn–Rourke cylinder

The link and colored surface have the same exterior on both sides. Inside the
window their old pieces are vertical products, their new pieces are rotations
of those products, and the new meridian is recorded separately.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)}

/-- The part of the turned diagram corresponding to the original pieces. -/
private noncomputable def TwistCylinder.turnInWindow (U : TwistCylinder) (p : Space) : Space := by
  classical
  exact if p ∈ U.window then U.rotate p else p

private theorem TwistCylinder.replaces_eq {U : TwistCylinder} {p q : Space} (h : U.replaces p q) :
    q = U.turnInWindow p := by
  classical
  by_cases hp : p ∈ U.window <;> simp [TwistCylinder.turnInWindow,hp,h.1,h.2]

private theorem TwistCylinder.image_turnInWindow (U : TwistCylinder) (S : Set Space) :
    U.turnInWindow '' S = (S \ U.window) ∪ U.rotate '' (S ∩ U.window) := by
  classical
  ext p
  constructor
  · rintro ⟨p,hp,rfl⟩
    by_cases h : p ∈ U.window
    · exact Or.inr ⟨p,⟨hp,h⟩,by simp [turnInWindow,h]⟩
    · exact Or.inl (by simpa [turnInWindow,h] using And.intro hp h)
  · rintro (⟨hp,ho⟩ | ⟨x,⟨hx,hi⟩,rfl⟩)
    · exact ⟨p,hp,by simp [turnInWindow,ho]⟩
    · exact ⟨x,hx,by simp [turnInWindow,hi]⟩

private theorem support_of_replacement {G H : ColoredRibbonSurface C [] []} {f : Space → Space}
    (h : ColoredReplacement (fun p q ↦ q = f p) G H) :
    H.surface.support = f '' G.surface.support := by
  have family {ι κ : Type} (e : ι ≃ κ) (A : ι → SmoothPatch) (B : κ → SmoothPatch)
      (eq : ∀ i x, x ∈ unitSquare → (B (e i)).param x = f ((A i).param x)) :
      (⋃ k, (B k).support) = f '' (⋃ i, (A i).support) := by
    rw [image_iUnion,← e.surjective.iUnion_comp]
    congr 1
    funext i
    change (B (e i)).param '' unitSquare = f '' ((A i).param '' unitSquare)
    rw [image_image]
    exact EqOn.image_eq (eq i)
  simp only [RibbonPieces.support,image_union]
  exact congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·)
    (family h.bands (fun i ↦ (G.surface.band i).toSmoothPatch)
      (fun i ↦ (H.surface.band i).toSmoothPatch) h.band_patch)
    (family h.annuli (fun i ↦ (G.surface.annulus i).toSmoothPatch)
      (fun i ↦ (H.surface.annulus i).toSmoothPatch) h.annulus_patch))
    (family h.coupons (fun i ↦ (G.surface.coupon i).toSmoothPatch)
      (fun i ↦ (H.surface.coupon i).toSmoothPatch) h.coupon_patch)


namespace FennRourkeInsertion

variable (h : FennRourkeInsertion P Q)

/-- The spatial cores after insertion consist of the new meridian, the unchanged
exterior curves, and the vertical core segments after the prescribed turn. -/
theorem range_lifted_eq :
    range Q.link.lifted = h.cylinder.meridian '' Ico 0 (2 * Real.pi) ∪
      ((range P.link.lifted \ h.cylinder.window) ∪ h.cylinder.rotate ''
        {p ∈ h.cylinder.window | ∃ i, (⟨p.1,p.2.1⟩ : ℂ) = h.strands.position i}) := by
  have eq : range P.link.lifted ∩ h.cylinder.window =
      {p ∈ h.cylinder.window | ∃ i, (⟨p.1,p.2.1⟩ : ℂ) = h.strands.position i} := by
    ext p
    exact ⟨fun ⟨a,b⟩ ↦ ⟨b,(h.strands.link_section p b).mp a⟩,
      fun ⟨b,a⟩ ↦ ⟨(h.strands.link_section p b).mpr a,b⟩⟩
  rw [← eq,← TwistCylinder.image_turnInWindow]
  ext p
  constructor
  · rintro ⟨⟨k,t⟩,rfl⟩
    obtain ⟨k,rfl⟩ := h.components.surjective k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · exact Or.inl ⟨t,t.property,(h.meridian t).symm⟩
    · exact Or.inr ⟨_,⟨(i,t),rfl⟩,(TwistCylinder.replaces_eq (h.link_pieces (i,t))).symm⟩
  · rintro (⟨t,ht,rfl⟩ | ⟨_,⟨⟨i,t⟩,rfl⟩,rfl⟩)
    · exact ⟨(h.components 0,⟨t,ht⟩),h.meridian ⟨t,ht⟩⟩
    · exact ⟨(h.components i.succ,t),TwistCylinder.replaces_eq (h.link_pieces (i,t))⟩

/-- The turned surface consists of the unchanged exterior patches and the
images of precisely the prescribed horizontal strip sections at each height. -/
theorem graph_support_eq :
    Q.graph.surface.support = (P.graph.surface.support \ h.cylinder.window) ∪
      h.cylinder.rotate '' {p ∈ h.cylinder.window |
        ∃ j, (⟨p.1,p.2.1⟩ : ℂ) ∈ (h.strands.strip j).crossSection} := by
  let g := h.graph_pieces
  let a : ColoredReplacement (fun p q ↦ q = h.cylinder.turnInWindow p) P.graph Q.graph :=
    { g with
      band_patch := fun i u hu ↦ TwistCylinder.replaces_eq (g.band_patch i u hu)
      annulus_patch := fun i u hu ↦ TwistCylinder.replaces_eq (g.annulus_patch i u hu)
      coupon_patch := fun i u hu ↦ TwistCylinder.replaces_eq (g.coupon_patch i u hu) }
  rw [support_of_replacement a,TwistCylinder.image_turnInWindow]
  congr 2
  ext p
  exact ⟨fun ⟨a,b⟩ ↦ ⟨b,(h.strands.graph_section p b).mp a⟩,
    fun ⟨b,a⟩ ↦ ⟨(h.strands.graph_section p b).mpr a,b⟩⟩

end FennRourkeInsertion
end Turaev94.KirbyCalculus
