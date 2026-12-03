/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.VerticalIdentity
public import Turaev94.RibbonGraphs.CategoryLaws.Interchange
public import Turaev94.RibbonGraphs.CategoryLaws.ClassTensor
import Turaev94.RibbonGraphs.CategoryProofs.StackMatching

/-!
# Descending vertical stacking and verifying its quotient laws

A representative-independent stack operation has the vertical tangles as
units and satisfies interchange with juxtaposition. Associativity of its
representative stacks gives the category axiom on the quotient.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Existence and descent of geometric representatives give an operation on the two graph quotients. -/
theorem exists_stack_operation
    (existence : ∀ {r s t : List (SignedColor C)} (G : ColoredRibbonSurface C r s)
      (H : ColoredRibbonSurface C s t), ∃ L, Nonempty (StackedRepresentative G H L))
    (descent : ∀ {r s t : List (SignedColor C)} {G G' : ColoredRibbonSurface C r s}
      {H H' : ColoredRibbonSurface C s t} {L L' : ColoredRibbonSurface C r t},
      AmbientIsotopic G G' → AmbientIsotopic H H' → StackedRepresentative G H L →
      StackedRepresentative G' H' L' → AmbientIsotopic L L') :
    ∃ comp : ∀ {r s t : List (SignedColor C)}, RibbonGraphHom C r s → RibbonGraphHom C s t → RibbonGraphHom C r t,
      ∀ {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
        {L : ColoredRibbonSurface C r t}, StackedRepresentative G H L →
          comp G.isotopyClass H.isotopyClass = L.isotopyClass := by
  let stack {r s t : List (SignedColor C)} (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t) :=
    (existence G H).choose
  have isStack {r s t : List (SignedColor C)} (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t) :
      StackedRepresentative G H (stack G H) := (existence G H).choose_spec.some
  refine ⟨fun {_ _ _} g h ↦ Quotient.map₂ stack (fun G G' hg H H' hh ↦
    descent hg hh (isStack G H) (isStack G' H')) g h,?_⟩
  intro r s t G H L h
  exact (isStack G H).isotopyClass_eq h

variable (existence : ∀ {r s t : List (SignedColor C)} (G : ColoredRibbonSurface C r s)
    (H : ColoredRibbonSurface C s t), ∃ L, Nonempty (StackedRepresentative G H L))
  (comp : ∀ {r s t : List (SignedColor C)}, RibbonGraphHom C r s → RibbonGraphHom C s t → RibbonGraphHom C r t)
  (realizes : ∀ {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    {L : ColoredRibbonSurface C r t}, StackedRepresentative G H L → comp G.isotopyClass H.isotopyClass = L.isotopyClass)

include existence realizes in
theorem stack_operation_id_comp {r s : List (SignedColor C)} (g : RibbonGraphHom C r s) :
    comp (verticalTangle r).val.isotopyClass g = g := by
  induction g using Quotient.inductionOn with | _ G
  obtain ⟨L,⟨p⟩⟩ := existence (verticalTangle r).val G
  exact (realizes p).trans p.ambientIsotopic_vertical_lower.isotopyClass_eq.symm

include existence realizes in
theorem stack_operation_comp_id {r s : List (SignedColor C)} (g : RibbonGraphHom C r s) :
    comp g (verticalTangle s).val.isotopyClass = g := by
  induction g using Quotient.inductionOn with | _ G
  obtain ⟨L,⟨p⟩⟩ := existence G (verticalTangle s).val
  exact (realizes p).trans p.ambientIsotopic_vertical_upper.isotopyClass_eq.symm

include existence realizes in
theorem stack_operation_assoc
    (assoc : ∀ {r s t u : List (SignedColor C)} {G : ColoredRibbonSurface C r s}
      {H : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C t u}
      {A : ColoredRibbonSurface C r t} {B : ColoredRibbonSurface C s u} {X Y : ColoredRibbonSurface C r u},
      StackedRepresentative G H A → StackedRepresentative H K B →
      StackedRepresentative A K X → StackedRepresentative G B Y → AmbientIsotopic X Y)
    {r s t u : List (SignedColor C)} (g : RibbonGraphHom C r s) (h : RibbonGraphHom C s t) (k : RibbonGraphHom C t u) :
    comp (comp g h) k = comp g (comp h k) := by
  induction g using Quotient.inductionOn with | _ G
  induction h using Quotient.inductionOn with | _ H
  induction k using Quotient.inductionOn with | _ K
  obtain ⟨A,⟨a⟩⟩ := existence G H
  obtain ⟨B,⟨b⟩⟩ := existence H K
  obtain ⟨X,⟨x⟩⟩ := existence A K
  obtain ⟨Y,⟨y⟩⟩ := existence G B
  change comp (comp G.isotopyClass H.isotopyClass) K.isotopyClass = comp G.isotopyClass (comp H.isotopyClass K.isotopyClass)
  rw [realizes a,realizes b,realizes x,realizes y]
  exact (assoc a b x y).isotopyClass_eq

include existence realizes in
theorem stack_operation_interchange {r s t u v w : List (SignedColor C)}
    (g : RibbonGraphHom C r s) (h : RibbonGraphHom C t u) (i : RibbonGraphHom C s v) (j : RibbonGraphHom C u w) :
    comp (g.juxtapose h) (i.juxtapose j) = (comp g i).juxtapose (comp h j) := by
  induction g using Quotient.inductionOn with | _ G
  induction h using Quotient.inductionOn with | _ H
  induction i using Quotient.inductionOn with | _ I
  induction j using Quotient.inductionOn with | _ J
  obtain ⟨L,⟨l⟩⟩ := existence G I
  obtain ⟨N,⟨n⟩⟩ := existence H J
  obtain ⟨X,⟨x⟩⟩ := existence (G.juxtapose H) (I.juxtapose J)
  change comp (G.juxtapose H).isotopyClass (I.juxtapose J).isotopyClass = (comp G.isotopyClass I.isotopyClass).juxtapose (comp H.isotopyClass J.isotopyClass)
  rw [realizes x,realizes l,realizes n]
  exact (ambientIsotopic_interchange (G.isJuxtaposition_juxtapose H) (I.isJuxtaposition_juxtapose J)
    x l n (L.isJuxtaposition_juxtapose N)).isotopyClass_eq

end Turaev94.RibbonGraphs

