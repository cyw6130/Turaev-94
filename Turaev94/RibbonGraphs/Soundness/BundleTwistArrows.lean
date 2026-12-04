/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.WordSoundness

/-!
# Strict tensor calculations on geometric boundary lists

The upward turn is initially a geometric arrow. Working directly with the
arrows of the geometric category allows the two snake equations to determine
it from its action on the cup.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BundleTwist.Arrows

open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (M : RibbonGraphCategoryData C) {a b c d e f g h : List (SignedColor C)}

abbrev Hom (a b : List (SignedColor C)) := M.category.toQuiver.Hom a b

abbrev seq (x : Hom M a b) (y : Hom M b c) : Hom M a c := @CategoryStruct.comp _ M.category.toCategoryStruct _ _ _ x y

abbrev one (a : List (SignedColor C)) : Hom M a a := @CategoryStruct.id _ M.category.toCategoryStruct a

@[elab_without_expected_type] def par (x : Hom M a b) (y : Hom M c d) : Hom M (a++c) (b++d) := by
  letI := M.category
  letI := M.monoidal
  exact @Quiver.Hom.cast (RibbonGraphCat C) M.category.toQuiver _ _ _ _ (M.append a c) (M.append b d) (x ⊗ₘ y)

theorem seq_assoc (x : Hom M a b) (y : Hom M b c) (z : Hom M c d) :
    seq M (seq M x y) z = seq M x (seq M y z) := @Category.assoc _ M.category _ _ _ _ x y z

theorem one_seq (x : Hom M a b) : seq M (one M a) x = x := @Category.id_comp _ M.category _ _ x

theorem seq_one (x : Hom M a b) : seq M x (one M b) = x := @Category.comp_id _ M.category _ _ x

theorem par_one (a b : List (SignedColor C)) : par M (one M a) (one M b) = one M (a++b) :=
  @RibbonWord.evalInGeom_tensor_id C _ _ _ _ M.category M.monoidal (fun s ↦ s) M.same M.append a b

theorem par_heq (x : Hom M a b) (y : Hom M c d) :
    letI := M.category
    letI := M.monoidal
    HEq (par M x y) (x ⊗ₘ y) := by
  let := M.category
  let := M.monoidal
  exact @Quiver.Hom.cast_heq (RibbonGraphCat C) M.category.toQuiver _ _ _ _ (M.append a c) (M.append b d) _

theorem par_seq (x : Hom M a b) (y : Hom M b c) (z : Hom M d e) (w : Hom M e f) :
    par M (seq M x y) (seq M z w) = seq M (par M x z) (par M y w) := by
  let := M.category
  let := M.monoidal
  apply eq_of_heq
  refine (par_heq M _ _).trans ?_
  change HEq ((x ≫ y) ⊗ₘ (z ≫ w)) _
  erw [← tensorHom_comp_tensorHom]
  exact heq_comp (M.append a d) (M.append b e) (M.append c f) (par_heq M x z).symm (par_heq M y w).symm

private theorem tensors {R : Type*} [Category* R] [MonoidalCategory R] {a b c d a' b' c' d' : R}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {g : c ⟶ d} {f' : a' ⟶ b'} {g' : c' ⟶ d'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst a' b' c' d'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem natural {R : Type*} [Category* R] {a b a' b' : R} (ha : a = a') (hb : b = b')
    {i : a ⟶ a'} {j : b ⟶ b'} (hi : HEq i (𝟙 a')) (hj : HEq j (𝟙 b'))
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≫ j = i ≫ g) : HEq f g := by
  subst a' b'
  rw [eq_of_heq hi,eq_of_heq hj,Category.id_comp,Category.comp_id] at h
  exact heq_of_eq h

private theorem ids {R : Type*} [Category* R] {a b : R} (e : a = b) : HEq (𝟙 a) (𝟙 b) := by cases e; rfl

theorem par_assoc (x : Hom M a b) (y : Hom M c d) (z : Hom M e f) :
    HEq (par M (par M x y) z) (par M x (par M y z)) := by
  let := M.category
  let := M.monoidal
  have left (p q r : RibbonGraphCat C) : (p ⊗ q) ⊗ r = (List.append (List.append p q) r : List (SignedColor C)) := by erw [M.append,M.append]
  have right (p q r : RibbonGraphCat C) : p ⊗ q ⊗ r = (List.append (List.append p q) r : List (SignedColor C)) := by
    erw [M.append q r,M.append]
    exact (List.append_assoc p q r).symm
  have strict (p q r) := (M.assoc p q r).trans (ids (right p q r).symm)
  have nat := natural ((left a c e).trans (right a c e).symm) ((left b d f).trans (right b d f).symm)
    (strict a c e) (strict b d f) (associator_naturality x y z)
  exact (par_heq M _ _).trans ((tensors (M.append a c).symm (M.append b d).symm rfl rfl
    (par_heq M x y) (HEq.refl z)).trans (nat.trans ((tensors rfl rfl (M.append c e) (M.append d f)
    (HEq.refl x) (par_heq M y z).symm).trans (par_heq M _ _).symm)))

theorem empty_left (x : Hom M a b) : par M (one M []) x = x := by
  let := M.category
  let := M.monoidal
  have unit (a : RibbonGraphCat C) : 𝟙_ (RibbonGraphCat C) ⊗ a = a := by erw [M.unit,M.append]; rfl
  have n := natural (unit a) (unit b) (M.unitors a).1 (M.unitors b).1 (leftUnitor_naturality x)
  apply eq_of_heq
  refine (par_heq M _ _).trans ((tensors M.unit.symm M.unit.symm rfl rfl (ids M.unit.symm) (HEq.refl x)).trans ?_)
  erw [id_tensorHom]
  exact n

theorem empty_right (x : Hom M a b) : HEq (par M x (one M [])) x := by
  let := M.category
  let := M.monoidal
  have unit (a : RibbonGraphCat C) : a ⊗ 𝟙_ (RibbonGraphCat C) = a := by erw [M.unit,M.append]; exact List.append_nil a
  have n := natural (unit a) (unit b) (M.unitors a).2 (M.unitors b).2 (rightUnitor_naturality x)
  refine (par_heq M _ _).trans ((tensors rfl rfl M.unit.symm M.unit.symm (HEq.refl x) (ids M.unit.symm)).trans ?_)
  erw [tensorHom_id]
  exact n

theorem left_seq (a : List (SignedColor C)) (x : Hom M b c) (y : Hom M c d) :
    par M (one M a) (seq M x y) = seq M (par M (one M a) x) (par M (one M a) y) := by
  simpa only [seq_one] using par_seq M (one M a) (one M a) x y

theorem right_seq (x : Hom M a b) (y : Hom M b c) (d : List (SignedColor C)) :
    par M (seq M x y) (one M d) = seq M (par M x (one M d)) (par M y (one M d)) := by
  simpa only [seq_one] using par_seq M x y (one M d) (one M d)

theorem par_then_right (x : Hom M a b) (y : Hom M c d) :
    seq M (par M x (one M c)) (par M (one M b) y) = par M x y := by
  rw [← par_seq,seq_one,one_seq]

theorem par_then_left (x : Hom M a b) (y : Hom M c d) :
    seq M (par M (one M a) y) (par M x (one M d)) = par M x y := by
  rw [← par_seq,one_seq,seq_one]

end Turaev94.RibbonGraphs.BundleTwist.Arrows
