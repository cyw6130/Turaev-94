/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.StrandPass

/-!
# Moving a transverse crossing through a height extremum

When the crossing passes from one leg of the cup to the other, both regular
pictures read a cup followed by one crossing. The signs and positions of the
crossings change. Cutting the strand-pass identity after its first crossing
gives the two words in Figure I.4.7. Cutting before the last crossing gives
the corresponding cap identity.
-/

@[expose] public section

namespace Turaev94.WordEquiv

open CategoryTheory MonoidalCategory RibbonWord WordBoundary

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {mode : Bool}

private theorem cancel_last_pass {M : Type*} [Category* M] {X Y Z W : M}
    (p : X ⟶ W) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (k : W ⟶ Z)
    (pass : p = f ≫ g ≫ h) (cancel : h ≫ k = 𝟙 Z) : p ≫ k = f ≫ g := by
  rw [pass,Category.assoc,Category.assoc,cancel,Category.comp_id]

private theorem cancel_first_pass {M : Type*} [Category* M] {X Y Z W : M}
    (p : X ⟶ W) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (k : Y ⟶ X)
    (pass : (f ≫ g) ≫ h = p) (cancel : k ≫ f = 𝟙 Y) : g ≫ h = k ≫ p := by
  rw [← pass,Category.assoc,← Category.assoc k,cancel,Category.id_comp]

/-- The crossing changes legs above a two-output feature, for either overpass
and any orientations. Both possible cups have this boundary type. -/
theorem crossing_through_minimum (σ : CrossingSign) (a b c : SignedColor C)
    (w : RibbonWord [] [b,c]) (allowed : w.CouponFree ∨ mode = true) :
    WordEquiv mode
      ((w.tensor (.id [a])).comp ((RibbonWord.id [b]).tensor (crossing σ.reverse c a)))
      (((RibbonWord.id [a]).tensor w).comp ((crossing σ a b).tensor (.id [c]))) := by
  have pass := passes_word σ a w allowed
  unfold Passes at pass
  rw [rightPass_pair] at pass
  let U := strand mode a
  let B := strand mode b
  let V := strand mode c
  change 𝟙 _ ≫ ofWord mode w ▷ U =
    U ◁ ofWord mode w ≫ swap mode σ a b ▷ V ≫ B ◁ swap mode σ a c at pass
  rw [Category.id_comp] at pass
  apply (ofWord_eq_iff ..).mp
  change ofWord mode w ▷ U ≫ B ◁ swap mode σ.reverse c a =
    U ◁ ofWord mode w ≫ swap mode σ a b ▷ V
  exact cancel_last_pass _ (U ◁ ofWord mode w) (swap mode σ a b ▷ V) (B ◁ swap mode σ a c)
    (B ◁ swap mode σ.reverse c a) pass
    ((whiskerLeft_comp B _ _).symm.trans
      ((congrArg (fun h ↦ B ◁ h) (swap_cancel σ a c)).trans (whiskerLeft_id ..)))

/-- The corresponding crossing change on the two incoming legs of a maximum. -/
theorem crossing_through_maximum (σ : CrossingSign) (a b c : SignedColor C)
    (w : RibbonWord [b,c] []) (allowed : w.CouponFree ∨ mode = true) :
    WordEquiv mode
      (((RibbonWord.id [b]).tensor (crossing σ a c)).comp (w.tensor (.id [a])))
      (((crossing σ.reverse b a).tensor (.id [c])).comp ((RibbonWord.id [a]).tensor w)) := by
  have pass := passes_word σ a w allowed
  unfold Passes at pass
  rw [rightPass_pair] at pass
  let U := strand mode a
  let B := strand mode b
  let V := strand mode c
  change (swap mode σ a b ▷ V ≫ B ◁ swap mode σ a c) ≫ ofWord mode w ▷ U =
    U ◁ ofWord mode w ≫ 𝟙 _ at pass
  rw [Category.comp_id] at pass
  apply (ofWord_eq_iff ..).mp
  change B ◁ swap mode σ a c ≫ ofWord mode w ▷ U =
    swap mode σ.reverse b a ▷ V ≫ U ◁ ofWord mode w
  have cancel : swap mode σ.reverse b a ≫ swap mode σ a b = 𝟙 _ := by
    cases σ <;> exact swap_cancel ..
  exact cancel_first_pass _ (swap mode σ a b ▷ V) (B ◁ swap mode σ a c) (ofWord mode w ▷ U)
    (swap mode σ.reverse b a ▷ V) pass
    (by rw [← comp_whiskerRight,cancel,id_whiskerRight])

end Turaev94.WordEquiv
