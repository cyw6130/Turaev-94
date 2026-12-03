/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.CategoryProofs.TangleClasses
import Turaev94.RibbonGraphs.JuxtaposedSurface
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The strict monoidal inclusion of coupon-free classes

In the category of graph classes the coupon count adds under composition and
tensor. Its zero fiber contains every isomorphism, since composing with the
inverse gives count zero. This gives unitors and associators in the tangle
category and lets the inclusion use identity monoidal comparisons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory

attribute [local instance 1100] CategoryStruct.toQuiver

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [cat : Category.{max u v} (RibbonGraphCat C)] [MonoidalCategory (RibbonGraphCat C)]

/-- Restrict a graph category with additive coupon count to the quotient of tangles. -/
private theorem exists_tangle_inclusion_of_count
    (same : ∀ s t : RibbonGraphCat C, cat.toQuiver.Hom s t = RibbonGraphHom C s t)
    (unit : 𝟙_ (RibbonGraphCat C) = ([] : List (SignedColor C)))
    (append : ∀ s t : RibbonGraphCat C, s ⊗ t = (List.append s t : List (SignedColor C)))
    (count : ∀ {s t : RibbonGraphCat C}, (s ⟶ t) → ℕ)
    (count_eq : ∀ {s t : RibbonGraphCat C} (f : s ⟶ t),
      count f = (cast (same s t) f).couponCount)
    (count_id : ∀ s : RibbonGraphCat C, count (𝟙 s) = 0)
    (count_comp : ∀ {r s t : RibbonGraphCat C} (f : r ⟶ s) (g : s ⟶ t),
      count (f ≫ g) = count f + count g)
    (count_tensor : ∀ {r s t u : RibbonGraphCat C} (f : r ⟶ s) (g : t ⟶ u),
      count (f ⊗ₘ g) = count f + count g) :
    let R := RibbonGraphCat C
    let T := RibbonTangleCat C
    ∃ tcat : Category.{max u v} T, letI := tcat
    ∃ tsame : ∀ s t : T, tcat.toQuiver.Hom s t = RibbonTangleHom C s t,
    ∃ ttensor : MonoidalCategory T, letI := ttensor
    ∃ incl : T ⥤ R, (∀ s : T, incl.obj s = (s : R)) ∧ incl.Faithful ∧
      (𝟙_ T = ([] : List (SignedColor C))) ∧
      (∀ s t : T, s ⊗ t = List.append s t) ∧
      (∃ mon : incl.Monoidal, letI := mon
        HEq (Functor.Monoidal.εIso incl).hom (𝟙 (𝟙_ R)) ∧
        ∀ s t : T, HEq (Functor.Monoidal.μIso incl s t).hom
          (@CategoryStruct.id R cat.toCategoryStruct (List.append s t))) ∧
      ∀ (s t : T) (g : RibbonTangleHom C s t),
        HEq (incl.map (cast (tsame s t).symm g)) (cast (same s t).symm g.toRibbonGraphHom) := by
  let R := RibbonGraphCat C
  let T := RibbonTangleCat C
  let embed {s t : R} (g : RibbonTangleHom C s t) : s ⟶ t :=
    cast (same s t).symm g.toRibbonGraphHom
  have inj {s t : R} : Function.Injective (@embed s t) :=
    (Equiv.cast (same s t).symm).injective.comp RibbonTangleHom.toRibbonGraphHom_injective
  have zero {s t : R} (g : RibbonTangleHom C s t) : count (embed g) = 0 := by
    rw [count_eq]
    simpa only [embed, cast_cast, cast_eq] using g.couponCount_toRibbonGraphHom
  let lift {s t : R} (f : s ⟶ t) (h : count f = 0) : RibbonTangleHom C s t :=
    RibbonTangleHom.equivZeroCoupons.symm ⟨cast (same s t) f, (count_eq f).symm.trans h⟩
  have map_lift {s t : R} (f : s ⟶ t) (h : count f = 0) : embed (lift f h) = f := by
    have he := congrArg Subtype.val (RibbonTangleHom.equivZeroCoupons.apply_symm_apply
      ⟨cast (same s t) f, (count_eq f).symm.trans h⟩)
    change cast (same s t).symm _ = f
    rw [show (lift f h).toRibbonGraphHom = cast (same s t) f from he, cast_cast, cast_eq]
  let tc : Category.{max u v} T := (show Category.{max u v} R from {
    Hom := RibbonTangleHom C
    id := fun s ↦ lift (𝟙 (s : R)) (count_id s)
    comp := fun f g ↦ lift (embed f ≫ embed g) (by rw [count_comp, zero, zero, Nat.zero_add])
    id_comp := fun f ↦ inj (by simp only [map_lift, Category.id_comp])
    comp_id := fun f ↦ inj (by simp only [map_lift, Category.comp_id])
    assoc := fun f g h ↦ inj (by simp only [map_lift, Category.assoc]) })
  let F : T ⥤ R := {
    obj := fun s ↦ s
    map := fun f ↦ embed f
    map_id := fun s ↦ map_lift _ (count_id s)
    map_comp := fun f g ↦ map_lift _ ((count_comp (embed f) (embed g)).trans (congrArg₂ Nat.add (zero f) (zero g))) }
  let faithful : F.Faithful := ⟨fun {_ _} ↦ inj⟩
  have iso_count {s t : R} (e : s ≅ t) : count e.hom = 0 := by
    have he := count_comp e.hom e.inv
    rw [e.hom_inv_id, count_id] at he
    omega
  let liftIso {s t : T} (e : F.obj s ≅ F.obj t) : s ≅ t := {
    hom := lift e.hom (iso_count e)
    inv := lift e.inv (iso_count e.symm)
    hom_inv_id := F.map_injective (by
      rw [F.map_comp, F.map_id]
      change embed (lift e.hom (iso_count e)) ≫ embed (lift e.inv (iso_count e.symm)) = _
      rw [map_lift _ (iso_count e), map_lift e.inv (iso_count e.symm), e.hom_inv_id])
    inv_hom_id := F.map_injective (by
      rw [F.map_comp, F.map_id]
      change embed (lift e.inv (iso_count e.symm)) ≫ embed (lift e.hom (iso_count e)) = _
      rw [map_lift e.inv (iso_count e.symm), map_lift _ (iso_count e), e.inv_hom_id]) }
  have left_zero (s : T) {t u : T} (g : t ⟶ u) : count (F.obj s ◁ F.map g) = 0 := by
    rw [← id_tensorHom, count_tensor, count_id, Nat.zero_add]
    exact zero g
  have right_zero {r s : T} (f : r ⟶ s) (t : T) : count (F.map f ▷ F.obj t) = 0 := by
    rw [← tensorHom_id, count_tensor, count_id, Nat.add_zero]
    exact zero f
  have tensor_zero {r s t u : T} (f : r ⟶ s) (g : t ⟶ u) :
      count (F.map f ⊗ₘ F.map g) = 0 :=
    (count_tensor _ _).trans (congrArg₂ Nat.add (zero f) (zero g))
  let ms : MonoidalCategoryStruct T := {
    tensorObj := fun s t ↦ (show R from F.obj s ⊗ F.obj t)
    tensorUnit := 𝟙_ R
    whiskerLeft := fun s _ _ g ↦ lift (F.obj s ◁ F.map g) (left_zero s g)
    whiskerRight := fun f t ↦ lift (F.map f ▷ F.obj t) (right_zero f t)
    tensorHom := fun f g ↦ lift (F.map f ⊗ₘ F.map g) (tensor_zero f g)
    associator := fun s t u ↦ liftIso (α_ (F.obj s) (F.obj t) (F.obj u))
    leftUnitor := fun s ↦ liftIso (λ_ (F.obj s))
    rightUnitor := fun s ↦ liftIso (ρ_ (F.obj s)) }
  have comparisons {x y : R} (f : x ⟶ y) : f = (Iso.refl x).inv ≫ f ≫ (Iso.refl y).hom := by simp
  have assoc_comparison (x y z : R) : (α_ x y z).hom =
      (((Iso.refl ((x ⊗ y) ⊗ z)).symm ≪≫ ((Iso.refl (x ⊗ y)).symm ⊗ᵢ Iso.refl z))
        ≪≫ α_ x y z ≪≫ ((Iso.refl x ⊗ᵢ Iso.refl (y ⊗ z)) ≪≫ Iso.refl _)).hom := by simp
  have left_comparison (x : R) : (λ_ x).hom =
      (((Iso.refl _).symm ≪≫ ((Iso.refl (𝟙_ R)).symm ⊗ᵢ Iso.refl x)) ≪≫ λ_ x).hom := by simp
  have right_comparison (x : R) : (ρ_ x).hom =
      (((Iso.refl _).symm ≪≫ (Iso.refl x ⊗ᵢ (Iso.refl (𝟙_ R)).symm)) ≪≫ ρ_ x).hom := by simp
  let data : Monoidal.InducingFunctorData F := {
    εIso := Iso.refl _
    μIso := fun _ _ ↦ Iso.refl _
    whiskerLeft_eq := fun s {_ _} g ↦ (map_lift (F.obj s ◁ F.map g) (left_zero s g)).trans (comparisons _)
    whiskerRight_eq := fun f t ↦ (map_lift (F.map f ▷ F.obj t) (right_zero f t)).trans (comparisons _)
    tensorHom_eq := fun f g ↦ (map_lift (F.map f ⊗ₘ F.map g) (tensor_zero f g)).trans (comparisons _)
    associator_eq := fun s t u ↦ (map_lift _ (iso_count (α_ (F.obj s) (F.obj t) (F.obj u)))).trans
      (assoc_comparison _ _ _)
    leftUnitor_eq := fun s ↦ (map_lift _ (iso_count (λ_ (F.obj s)))).trans (left_comparison _)
    rightUnitor_eq := fun s ↦ (map_lift _ (iso_count (ρ_ (F.obj s)))).trans (right_comparison _) }
  let tm := Monoidal.induced F data
  let fm := Monoidal.fromInducedMonoidal F data
  refine ⟨tc, fun _ _ ↦ rfl, tm, F, fun _ ↦ rfl, inferInstance, unit, append,
    ⟨fm, HEq.rfl, fun s t ↦ ?_⟩, fun _ _ _ ↦ HEq.rfl⟩
  have ids {x y : R} (h : x = y) : HEq (𝟙 x) (𝟙 y) := by cases h; rfl
  exact ids (append s t)

/-- The graph representative formulas induce the faithful strict monoidal inclusion of tangles. -/
theorem exists_tangle_inclusion
    (same : ∀ s t : RibbonGraphCat C, cat.toQuiver.Hom s t = RibbonGraphHom C s t)
    (unit : 𝟙_ (RibbonGraphCat C) = ([] : List (SignedColor C)))
    (append : ∀ s t : RibbonGraphCat C, s ⊗ t = (List.append s t : List (SignedColor C))) :
    let R := RibbonGraphCat C
    let arrow (s t : R) (g : RibbonGraphHom C s t) := cast (same s t).symm g
    (∀ s : R, arrow s s (verticalTangle s).val.isotopyClass = 𝟙 s) →
    (∀ (r s t : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t),
      (∃ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L)) ∧
      ∀ L : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H L) →
        arrow r t L.isotopyClass = arrow r s G.isotopyClass ≫ arrow s t H.isotopyClass) →
    (∀ (r s t u : R) (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C t u),
      ∀ L : ColoredRibbonSurface C (List.append r t) (List.append s u), IsJuxtaposition G H L →
        HEq (arrow (List.append r t) (List.append s u) L.isotopyClass)
          (arrow r s G.isotopyClass ⊗ₘ arrow t u H.isotopyClass)) →
    let T := RibbonTangleCat C
    ∃ tcat : Category.{max u v} T, letI := tcat
    ∃ tsame : ∀ s t : T, tcat.toQuiver.Hom s t = RibbonTangleHom C s t,
    ∃ ttensor : MonoidalCategory T, letI := ttensor
    ∃ incl : T ⥤ R, (∀ s : T, incl.obj s = (s : R)) ∧ incl.Faithful ∧
      (𝟙_ T = ([] : List (SignedColor C))) ∧
      (∀ s t : T, s ⊗ t = List.append s t) ∧
      (∃ mon : incl.Monoidal, letI := mon
        HEq (Functor.Monoidal.εIso incl).hom (𝟙 (𝟙_ R)) ∧
        ∀ s t : T, HEq (Functor.Monoidal.μIso incl s t).hom
          (@CategoryStruct.id R cat.toCategoryStruct (List.append s t))) ∧
      ∀ (s t : T) (g : RibbonTangleHom C s t),
        HEq (incl.map (cast (tsame s t).symm g)) (cast (same s t).symm g.toRibbonGraphHom) := by
  intro R arrow hid hcomp htensor
  let count {s t : R} (f : s ⟶ t) := (cast (same s t) f).couponCount
  have rep {s t : R} (f : s ⟶ t) : ∃ G : ColoredRibbonSurface C s t, arrow s t G.isotopyClass = f := by
    obtain ⟨G,hG⟩ := Quotient.exists_rep (cast (same s t) f)
    exact ⟨G, (congrArg (cast (same s t).symm) hG).trans (by simp)⟩
  have count_arrow {s t : R} (g : RibbonGraphHom C s t) : count (arrow s t g) = g.couponCount := by
    simp only [count, arrow, cast_cast, cast_eq]
  have count_heq {r s t u : R} (hr : r = t) (hs : s = u) {f : r ⟶ s} {g : t ⟶ u}
      (h : HEq f g) : count f = count g := by
    subst t u
    rw [eq_of_heq h]
  apply exists_tangle_inclusion_of_count same unit append (@count) (fun _ ↦ rfl)
  · intro s
    rw [← hid, count_arrow]
    rfl
  · intro r s t f g
    obtain ⟨G,rfl⟩ := rep f
    obtain ⟨H,rfl⟩ := rep g
    obtain ⟨⟨L,⟨h⟩⟩,realizes⟩ := hcomp r s t G H
    rw [← realizes L ⟨h⟩, count_arrow, count_arrow, count_arrow]
    exact h.couponCount_eq
  · intro r s t u f g
    obtain ⟨G,rfl⟩ := rep f
    obtain ⟨H,rfl⟩ := rep g
    obtain ⟨L,hL⟩ := exists_juxtaposition G H
    rw [← count_heq (append r t).symm (append s u).symm (htensor r s t u G H L hL),
      count_arrow G.isotopyClass, count_arrow H.isotopyClass]
    exact (count_arrow L.isotopyClass).trans hL.couponCount_eq

end Turaev94.RibbonGraphs

