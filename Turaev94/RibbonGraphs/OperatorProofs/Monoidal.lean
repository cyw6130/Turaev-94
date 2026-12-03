/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Diagram
public import Turaev94.RibbonGraphs.OperatorProofs.Evaluation
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The strong monoidal structure on the ribbon operator

The tensorator combines ordered boundary tensors and transports along the identification
of the source tensor with list append. Its coherence follows from the associator and
unitors in the target and its naturality from juxtaposition of presenting words.
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private theorem boundary_cons_transport (a : SignedColor C) {r s : List (SignedColor C)}
    (h : r = s) :
    eqToHom (congrArg boundaryObject (congrArg (a :: ·) h)) =
      a.object ◁ eqToHom (congrArg boundaryObject h) := by
  subst s
  simp [boundaryObject]
  rfl

private theorem boundary_append_assoc (a b c : List (SignedColor C)) :
    eqToHom (congrArg boundaryObject (List.append_assoc a b c)) ≫
      (boundaryAppendIso a (b ++ c)).hom ≫ boundaryObject a ◁ (boundaryAppendIso b c).hom =
    (boundaryAppendIso (a ++ b) c).hom ≫
      (boundaryAppendIso a b).hom ▷ boundaryObject c ≫
        (α_ (boundaryObject a) (boundaryObject b) (boundaryObject c)).hom := by
  induction a with
  | nil =>
    dsimp only [List.nil_append, boundaryAppendIso, boundaryObject, Iso.symm, eqToHom_refl]
    monoidal
  | cons x r ih =>
    dsimp only [List.cons_append, boundaryAppendIso, boundaryObject, Iso.trans, Iso.symm,
      whiskerLeftIso]
    erw [boundary_cons_transport x (List.append_assoc r b c)]
    have h := congrArg (fun k : boundaryObject ((r ++ b) ++ c) ⟶
        boundaryObject r ⊗ boundaryObject b ⊗ boundaryObject c =>
      x.object ◁ k ⊗≫ 𝟙 ((x.object ⊗ boundaryObject r) ⊗ boundaryObject b ⊗ boundaryObject c)) ih
    refine Eq.trans ?_ (h.trans ?_) <;> monoidal

private theorem boundary_append_nil (s : List (SignedColor C)) :
    eqToHom (congrArg boundaryObject (List.append_nil s)) =
      (boundaryAppendIso s []).hom ≫ (ρ_ (boundaryObject s)).hom := by
  induction s with
  | nil =>
    change 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom
    monoidal
  | cons x r ih =>
    dsimp only [boundaryAppendIso, boundaryObject, Iso.trans, Iso.symm, whiskerLeftIso]
    erw [boundary_cons_transport x (List.append_nil r), ih]
    monoidal

variable (s t : List (SignedColor C)) {k : List (SignedColor C)}

/-- Combine two boundary tensors and transport to the indicated source boundary. -/
def tensorator (hk : k = s ++ t) : boundaryObject s ⊗ boundaryObject t ≅ boundaryObject k :=
  (boundaryAppendIso s t).symm ≪≫ eqToIso (congrArg boundaryObject hk.symm)

theorem tensorator_hom_heq (hk : k = s ++ t) :
    HEq (tensorator s t hk).hom (boundaryAppendIso s t).inv :=
  comp_eqToHom_heq _ (congrArg boundaryObject hk.symm)

theorem tensorator_associativity (r s t : List (SignedColor C)) {a b l k : List (SignedColor C)}
    (ha : a = r ++ s) (hb : b = s ++ t) (hl : l = a ++ t) (hk : k = r ++ b) (e : l = k) :
    (tensorator a t hl).inv ≫ (tensorator r s ha).inv ▷ boundaryObject t ≫
        (α_ (boundaryObject r) (boundaryObject s) (boundaryObject t)).hom =
      eqToHom (congrArg boundaryObject e) ≫ (tensorator r b hk).inv ≫
        boundaryObject r ◁ (tensorator s t hb).inv := by
  subst ha
  subst hb
  subst hl
  subst hk
  simpa only [tensorator, Iso.trans_inv, Iso.symm_inv, eqToIso_refl, Iso.refl_inv,
    Category.id_comp] using (boundary_append_assoc r s t).symm

theorem tensorator_left_unit (s : List (SignedColor C)) {u k : List (SignedColor C)}
    (hu : u = []) (hk : k = u ++ s) (e : s = k) :
    (λ_ (boundaryObject s)).inv = eqToHom (congrArg boundaryObject e) ≫
      (tensorator u s hk).inv ≫ (eqToHom (congrArg boundaryObject hu)) ▷ boundaryObject s := by
  subst hu
  subst k
  change (λ_ (boundaryObject s)).inv = 𝟙 _ ≫ (𝟙 _ ≫ (λ_ (boundaryObject s)).inv) ≫
    (𝟙 (𝟙_ C)) ▷ boundaryObject s
  simp

theorem tensorator_right_unit (s : List (SignedColor C)) {u k : List (SignedColor C)}
    (hu : u = []) (hk : k = s ++ u) (e : s = k) :
    (ρ_ (boundaryObject s)).inv = eqToHom (congrArg boundaryObject e) ≫
      (tensorator s u hk).inv ≫ boundaryObject s ◁ eqToHom (congrArg boundaryObject hu) := by
  subst hu
  subst hk
  simp only [tensorator, eqToIso_refl, Iso.trans_inv, Iso.refl_inv, Iso.symm_inv,
    Category.id_comp, eqToHom_refl, whiskerLeft_id, Category.comp_id]
  have split : eqToHom (congrArg boundaryObject (List.append_nil s)) ≫
      (ρ_ (boundaryObject s)).inv = (boundaryAppendIso s []).hom := by
    rw [boundary_append_nil]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  rw [← split]
  change (ρ_ (boundaryObject s)).inv = eqToHom (congrArg boundaryObject e) ≫
    eqToHom (congrArg boundaryObject (List.append_nil s)) ≫ (ρ_ (boundaryObject s)).inv
  simp

end Turaev94.OperatorProofs

namespace Turaev94.OperatorProofs.PresentedArrows

open CategoryTheory MonoidalCategory TauCeti

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [cat : Category.{max u v} (RibbonGraphCat C)] [M : MonoidalCategory (RibbonGraphCat C)]
  (P : PresentedArrows C)
  (append_eq : ∀ s t : RibbonGraphCat C, s ⊗ t = (List.append s t : List (SignedColor C)))
  (tensor_arrow : ∀ {a b c d : RibbonGraphCat C} (f : RibbonWord a b) (g : RibbonWord c d),
    HEq (P.arrow (f.tensor g)) (P.arrow f ⊗ₘ P.arrow g))

include tensor_arrow in
private theorem split_natural {a b c d : RibbonGraphCat C}
    (f : cat.toQuiver.Hom a b) (g : cat.toQuiver.Hom c d) :
    (tensorator a c (append_eq a c)).inv ≫ (P.operator.map f ⊗ₘ P.operator.map g) =
      P.operator.map (f ⊗ₘ g) ≫ (tensorator b d (append_eq b d)).inv := by
  obtain ⟨w, rfl⟩ := P.surjective f
  obtain ⟨v, rfl⟩ := P.surjective g
  have h := (conj_eqToHom_iff_heq _ _ (append_eq a c) (append_eq b d)).mpr
    (tensor_arrow w v).symm
  erw [h, P.operator.map_comp, P.operator.map_comp, eqToHom_map,
    eqToHom_map, P.operator_map_arrow, P.operator_map_arrow, P.operator_map_arrow]
  dsimp only [operator, evalWord, tensorator, Iso.trans_inv, eqToIso, Iso.symm_inv]
  simp
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

private theorem iso_eq_transport {A : Type*} [Category* A] {a b c : A}
    (i : a ≅ b) (ha : a = c) (hb : b = c) (h : HEq i.hom (𝟙 c)) :
    i = eqToIso (ha.trans hb.symm) := by
  subst a b
  exact Iso.ext (eq_of_heq h)

variable (unit_eq : 𝟙_ (RibbonGraphCat C) = ([] : List (SignedColor C)))
  (unitors : ∀ s : RibbonGraphCat C, HEq (M.leftUnitor s).hom (cat.id s) ∧
    HEq (M.rightUnitor s).hom (cat.id s))
  (assoc : ∀ r s t : RibbonGraphCat C, HEq (M.associator r s t).hom
    (cat.id (List.append (List.append r s) t)))

include append_eq tensor_arrow unit_eq unitors assoc in
/-- Juxtaposition and the strict geometric unitors and associator give the normalized
strong monoidal structure on word evaluation. -/
theorem exists_operator_monoidal :
    ∃ mon : P.operator.Monoidal, letI := mon
      HEq (Functor.Monoidal.εIso P.operator).hom (𝟙 (𝟙_ C)) ∧
      ∀ s t : RibbonGraphCat C,
        HEq (Functor.Monoidal.μIso P.operator s t).hom (boundaryAppendIso s t).inv := by
  let ε : 𝟙_ C ≅ P.operator.obj (𝟙_ (RibbonGraphCat C)) :=
    eqToIso (congrArg (boundaryObject (C := C)) unit_eq.symm)
  let μ (s t : RibbonGraphCat C) :
      P.operator.obj s ⊗ P.operator.obj t ≅ P.operator.obj (s ⊗ t) := tensorator s t (append_eq s t)
  let core : P.operator.CoreMonoidal := Functor.CoreMonoidal.mk' ε μ
    (fun f x => by
      rw [← tensorHom_id, ← P.operator.map_id, ← tensorHom_id]
      exact split_natural P append_eq tensor_arrow f (cat.id x))
    (fun x f => by
      rw [← id_tensorHom, ← P.operator.map_id, ← id_tensorHom]
      exact split_natural P append_eq tensor_arrow (cat.id x) f)
    (fun x y z => by
      have l : (x ⊗ y) ⊗ z = (List.append (List.append x y) z : List (SignedColor C)) :=
        (append_eq _ _).trans (congrArg (fun a : RibbonGraphCat C => List.append a z) (append_eq x y))
      have r : x ⊗ (y ⊗ z) = (List.append (List.append x y) z : List (SignedColor C)) :=
        (append_eq _ _).trans ((congrArg (List.append x) (append_eq y z)).trans (List.append_assoc ..).symm)
      rw [iso_eq_transport _ l r (assoc x y z), eqToIso.hom, eqToHom_map]
      exact tensorator_associativity x y z (append_eq _ _) (append_eq _ _) (append_eq _ _)
        (append_eq _ _) (l.trans r.symm))
    (fun x => by
      have h : (𝟙_ (RibbonGraphCat C)) ⊗ x = x :=
        (append_eq _ _).trans (congrArg (fun a : RibbonGraphCat C => List.append a x) unit_eq)
      rw [iso_eq_transport _ h rfl (unitors x).1, eqToIso, eqToHom_map]
      exact tensorator_left_unit x unit_eq (append_eq _ _) h.symm)
    (fun x => by
      have h : x ⊗ (𝟙_ (RibbonGraphCat C)) = x :=
        (append_eq _ _).trans ((congrArg (List.append x) unit_eq).trans (List.append_nil x))
      rw [iso_eq_transport _ h rfl (unitors x).2, eqToIso, eqToHom_map]
      exact tensorator_right_unit x unit_eq (append_eq _ _) h.symm)
  exact ⟨core.toMonoidal, eqToHom_heq_id_dom _ _ (congrArg boundaryObject unit_eq.symm),
    fun s t => tensorator_hom_heq s t (append_eq s t)⟩

end Turaev94.OperatorProofs.PresentedArrows
