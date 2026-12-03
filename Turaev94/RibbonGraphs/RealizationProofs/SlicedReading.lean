/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SingleSlice

/-!
# Adjoining one geometrically identified event to a sliced word

The geometric slice determines the signed cut lists through its two contexts and
its local feature. Identifying those three readings with a prescribed strip
transports the rest of the slicing across the common boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.Slices

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t a b c : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- A geometric strip with its actual neighbors identified can be prepended to a
slicing with known word and event list. -/
theorem exists_step_read (S : HorizontalSlice D) (l r : List (SignedColor C)) (f : RibbonWord a b)
    (hl : S.leftContext.colors = l) (hr : S.rightContext.colors = r)
    (hf : S.feature.read = ⟨a,b,f⟩) (rest : Slices D ((l++b)++r) c) :
    ∃ d : Slices D ((l++a)++r) c, d.events = S.feature.event :: rest.events ∧
      d.readWord = ((((RibbonWord.id l).tensor f).tensor (.id r)).comp rest.readWord) := by
  subst l r
  let e := S.feature.read
  have gen (q : (A : List (SignedColor C)) × (B : List (SignedColor C)) × RibbonWord A B) (h : e = q)
      (u : Slices D ((S.leftContext.colors++q.2.1)++S.rightContext.colors) c) :
      ∃ d : Slices D ((S.leftContext.colors++q.1)++S.rightContext.colors) c,
        d.events = S.feature.event :: u.events ∧ d.readWord =
        ((((RibbonWord.id S.leftContext.colors).tensor q.2.2).tensor (.id S.rightContext.colors)).comp u.readWord) := by
    subst q
    exact ⟨.step S u,rfl,rfl⟩
  exact gen ⟨a,b,f⟩ hf rest

end Turaev94.RibbonGraphs.StandardProjection.Slices
