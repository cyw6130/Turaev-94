/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeometricEvaluation

/-!
# Strict unit and associativity laws for the geometric word evaluation

The strictness statements in I.2.3 identify the associator and the two unitors
with identities by heterogeneous equality. Naturality gives the corresponding
equalities on words after transport along the boundary-list equalities.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory MonoidalCategory RibbonGraphs

universe u v
section

variable {R : Type*} [Category* R]

private theorem tensor_heq [MonoidalCategory R] {a b c d a' b' c' d' : R}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : a ⟶ b} {g : c ⟶ d} {f' : a' ⟶ b'} {g' : c' ⟶ d'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst a' b' c' d'
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem heq_of_naturality {a b a' b' : R} (ha : a = a') (hb : b = b')
    {i : a ⟶ a'} {j : b ⟶ b'} (hi : HEq i (𝟙 a')) (hj : HEq j (𝟙 b'))
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≫ j = i ≫ g) : HEq f g := by
  subst a' b'
  rw [eq_of_heq hi, eq_of_heq hj, Category.id_comp, Category.comp_id] at h
  exact heq_of_eq h

private theorem identity_heq {a b : R} (h : a = b) : HEq (𝟙 a) (𝟙 b) := by cases h; rfl

end

variable {R : Type*} [Category.{max u v} R] [MonoidalCategory R]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (obj : List (SignedColor C) → R)
  (same : ∀ s t, (obj s ⟶ obj t) = RibbonGraphHom C s t)
  (append : ∀ s t, obj s ⊗ obj t = obj (s ++ t))
  {a b c d s t : List (SignedColor C)}

/-- Geometric evaluation of the associativity relation on juxtaposed words. -/
theorem evalInGeom_tensor_assoc
    (assoc : ∀ x y z, HEq (α_ (obj x) (obj y) (obj z)).hom (𝟙 (obj ((x ++ y) ++ z))))
    (f : RibbonWord a b) (g : RibbonWord c d) (h : RibbonWord s t) :
    evalInGeom obj same append (((f.tensor g).tensor h).castBoundary
      (List.append_assoc ..) (List.append_assoc ..)) =
      evalInGeom obj same append (f.tensor (g.tensor h)) := by
  have left (x y z) : (obj x ⊗ obj y) ⊗ obj z = obj ((x ++ y) ++ z) := by
    rw [append, append]
  have right (x y z) : obj x ⊗ obj y ⊗ obj z = obj ((x ++ y) ++ z) := by
    rw [append y z, append, List.append_assoc]
  have strict (x y z) := (assoc x y z).trans (identity_heq (right x y z).symm)
  let F := evalInGeom obj same append f
  let G := evalInGeom obj same append g
  let H := evalInGeom obj same append h
  have natural : HEq ((F ⊗ₘ G) ⊗ₘ H) (F ⊗ₘ (G ⊗ₘ H)) :=
    heq_of_naturality ((left a c s).trans (right a c s).symm)
      ((left b d t).trans (right b d t).symm) (strict a c s) (strict b d t)
      (associator_naturality F G H)
  apply eq_of_heq
  refine (evalInGeom_castBoundary_heq obj same append _ _ _).trans
    ((evalInGeom_tensor_heq obj same append _ _).trans ?_)
  refine (tensor_heq (append a c).symm (append b d).symm rfl rfl
    (evalInGeom_tensor_heq obj same append f g) (HEq.refl H)).trans (natural.trans ?_)
  exact (tensor_heq rfl rfl (append c s) (append d t) (HEq.refl F)
    (evalInGeom_tensor_heq obj same append g h).symm).trans
    (evalInGeom_tensor_heq obj same append f (g.tensor h)).symm

variable (unit : 𝟙_ R = obj [])

include unit

/-- The empty word on the left acts as the tensor unit. -/
theorem evalInGeom_tensor_unit_left (left : ∀ x, HEq (λ_ (obj x)).hom (𝟙 (obj x)))
    (f : RibbonWord s t) :
    evalInGeom obj same append ((id []).tensor f) = evalInGeom obj same append f := by
  let F := evalInGeom obj same append f
  have atUnit (x) : 𝟙_ R ⊗ obj x = obj x := by rw [unit, append]; rfl
  have natural := heq_of_naturality (atUnit s) (atUnit t) (left s) (left t)
    (leftUnitor_naturality F)
  apply eq_of_heq
  refine (evalInGeom_tensor_heq obj same append _ _).trans ?_
  refine (tensor_heq unit.symm unit.symm rfl rfl (identity_heq unit.symm) (HEq.refl F)).trans ?_
  rw [id_tensorHom]
  exact natural

/-- The empty word on the right acts as the tensor unit after the append transport. -/
theorem evalInGeom_tensor_unit_right (right : ∀ x, HEq (ρ_ (obj x)).hom (𝟙 (obj x)))
    (f : RibbonWord s t) :
    evalInGeom obj same append ((f.tensor (.id [])).castBoundary
      (List.append_nil _) (List.append_nil _)) = evalInGeom obj same append f := by
  let F := evalInGeom obj same append f
  have atUnit (x) : obj x ⊗ 𝟙_ R = obj x := by rw [unit, append, List.append_nil]
  have natural := heq_of_naturality (atUnit s) (atUnit t) (right s) (right t)
    (rightUnitor_naturality F)
  apply eq_of_heq
  refine (evalInGeom_castBoundary_heq obj same append _ _ _).trans
    ((evalInGeom_tensor_heq obj same append _ _).trans ?_)
  refine (tensor_heq rfl rfl unit.symm unit.symm (HEq.refl F) (identity_heq unit.symm)).trans ?_
  rw [tensorHom_id]
  exact natural

end Turaev94.RibbonWord
