/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.JoinedOrder
public import Turaev94.RibbonGraphs.CategoryProofs.ChainPieces

/-!
# The two surviving ends of an open chain

Following the directed core identifies each exterior base, including a base
attached to a coupon, with one end of exactly one open component.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

/-- Original parameter base at a directed end of a piece. -/
def StackBand.originalBase (b : StackBand G.surface H.surface) : Base → Base
  | .bottom => b.start G H
  | .top => (b.start G H).opposite

abbrev OpenComponent := {A : JoinedBand G.surface H.surface // ¬ A.IsClosed G.surface H.surface}
abbrev ClosedComponent := {A : JoinedBand G.surface H.surface // A.IsClosed G.surface H.surface}

namespace JoinedBand

theorem existsUnique_endPiece (A : OpenComponent G H) (a : Base) :
    ∃! b : A.val.Pieces G H, ¬ baseJoined G.surface H.surface b.val (b.val.originalBase G H a) := by
  cases a
  · exact A.val.existsUnique_initial G H A.property
  · exact A.val.existsUnique_terminal G H A.property

/-- The piece carrying an exterior base of an open chain. -/
noncomputable def endPiece (A : OpenComponent G H) (a : Base) : A.val.Pieces G H :=
  (existsUnique_endPiece G H A a).exists.choose

theorem endPiece_unjoined (A : OpenComponent G H) (a : Base) :
    ¬ baseJoined G.surface H.surface (endPiece G H A a).val ((endPiece G H A a).val.originalBase G H a) :=
  (existsUnique_endPiece G H A a).exists.choose_spec

theorem eq_endPiece (A : OpenComponent G H) (a : Base) {b : A.val.Pieces G H}
    (hb : ¬ baseJoined G.surface H.surface b.val (b.val.originalBase G H a)) :
    b = endPiece G H A a :=
  (existsUnique_endPiece G H A a).unique hb (endPiece_unjoined G H A a)

end JoinedBand

/-- The old surviving base, without its slot number. -/
abbrev SurvivingEnd := {p : StackBand G.surface H.surface × Base // ¬ baseJoined G.surface H.surface p.1 p.2}

/-- Directed bases of open chains enumerate precisely the original unjoined bases. -/
noncomputable def survivingEndEquiv : OpenComponent G H × Base ≃ SurvivingEnd G H := by
  let f (p : OpenComponent G H × Base) : SurvivingEnd G H :=
    let b := JoinedBand.endPiece G H p.1 p.2
    ⟨(b.val,b.val.originalBase G H p.2),JoinedBand.endPiece_unjoined G H p.1 p.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨A,a⟩ ⟨B,b⟩ h
    have hv := congrArg (fun q : SurvivingEnd G H ↦ q.val.1) h
    change (JoinedBand.endPiece G H A a).val = (JoinedBand.endPiece G H B b).val at hv
    have hAB : A = B := Subtype.ext ((JoinedBand.endPiece G H A a).property.symm.trans
      ((congrArg (joinedComponent G.surface H.surface) hv).trans (JoinedBand.endPiece G H B b).property))
    subst B
    have he := congrArg (fun q : SurvivingEnd G H ↦ q.val.2) h
    change (JoinedBand.endPiece G H A a).val.originalBase G H a =
      (JoinedBand.endPiece G H A b).val.originalBase G H b at he
    rw [hv] at he
    have hab : a = b := by
      cases a <;> cases b <;> try rfl
      · exact ((Base.eq_opposite_iff_ne ..).mp he rfl).elim
      · exact ((Base.eq_opposite_iff_ne ..).mp he.symm rfl).elim
    exact congrArg (A,·) hab
  · rintro ⟨⟨b,e⟩,he⟩
    let A : OpenComponent G H := ⟨joinedComponent G.surface H.surface b,fun hc ↦ he (hc b rfl e)⟩
    let a := if e = b.start G H then Base.bottom else Base.top
    have h : b.originalBase G H a = e := by
      dsimp only [a]; split
      · exact ‹e = _›.symm
      · exact ((Base.eq_opposite_iff_ne ..).mpr ‹e ≠ _›).symm
    have eq := JoinedBand.eq_endPiece G H A a (b := ⟨b,rfl⟩) (h ▸ he)
    refine ⟨(A,a),Subtype.ext (Prod.ext (congrArg Subtype.val eq.symm) ?_)⟩
    change (JoinedBand.endPiece G H A a).val.originalBase G H a = e
    rw [← eq]; exact h

end Turaev94.RibbonGraphs
