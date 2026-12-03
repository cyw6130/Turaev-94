/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition
public import Turaev94.RibbonGraphs.OperatorProofs.Evaluation

/-!
# The geometric interpretation of the ribbon word presentation

Each ribbon word presents a unique isotopy class, and each geometric hom has a word
representative. Transport to the supplied category takes word composition to stacking
and word tensor to juxtaposition.
-/

@[expose] public section

namespace Turaev94.OperatorProofs

open CategoryTheory RibbonGraphs StandardProjection

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

theorem realizes_readWord {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
    (d : SlicedProjection D) : d.readWord.Realizes G.isotopyClass :=
  ⟨G, D, d, rfl, .refl _⟩

theorem realizes_vertical (s : List (SignedColor C)) :
    (RibbonWord.id s).Realizes (verticalTangle s).val.isotopyClass :=
  realizes_readWord (verticalSlicing s)

variable (unique : ∀ (s t : List (SignedColor C)) (w : RibbonWord s t),
  ∃! g : RibbonGraphHom C s t, w.Realizes g)

/-- The isotopy class represented by a word in the geometric presentation. -/
noncomputable def wordClass (w : RibbonWord s t) : RibbonGraphHom C s t :=
  (unique s t w).exists.choose

theorem realizes_wordClass (w : RibbonWord s t) : w.Realizes (wordClass unique w) :=
  (unique s t w).exists.choose_spec

theorem realizes_iff_eq_wordClass (w : RibbonWord s t) (g : RibbonGraphHom C s t) :
    w.Realizes g ↔ g = wordClass unique w :=
  ⟨fun h => (unique s t w).unique h (realizes_wordClass unique w),
   fun h => h ▸ realizes_wordClass unique w⟩

theorem wordClass_eq_iff (identify : ∀ {G H : ColoredRibbonSurface C s t}
    {D : StandardProjection G} {E : StandardProjection H} (d : SlicedProjection D)
    (e : SlicedProjection E), d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)
    (f h : RibbonWord s t) :
    wordClass unique f = wordClass unique h ↔ WordEquiv true f h := by
  obtain ⟨G, D, d, hd, hf⟩ := realizes_wordClass unique f
  obtain ⟨H, E, e, he, hh⟩ := realizes_wordClass unique h
  rw [← hd, ← he, identify d e]
  exact ⟨fun h => hf.symm.trans (h.trans hh), fun h => hf.trans (h.trans hh.symm)⟩

theorem wordClass_surjective (cover : ∀ G : ColoredRibbonSurface C s t,
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : SlicedProjection D),
      d.realization = G.isotopyClass) : Function.Surjective (wordClass unique (s := s) (t := t)) := by
  intro g
  obtain ⟨G, rfl⟩ := Quotient.exists_rep g
  obtain ⟨H, D, d, hd⟩ := cover G
  exact ⟨d.readWord, ((realizes_iff_eq_wordClass unique _ _).mp ⟨H, D, d, hd, .refl _⟩).symm⟩

variable {r a b : List (SignedColor C)}

theorem exists_stacked_wordClass (f : RibbonWord r s) (h : RibbonWord s t)
    (stack : ∀ (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t) g,
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
      ((f.comp h).Realizes g ↔ ∃ K : ColoredRibbonSurface C r t,
        Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g)) :
    ∃ (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)
      (K : ColoredRibbonSurface C r t), G.isotopyClass = wordClass unique f ∧
      H.isotopyClass = wordClass unique h ∧ K.isotopyClass = wordClass unique (f.comp h) ∧
      Nonempty (StackedRepresentative G H K) := by
  obtain ⟨G, D, d, hG, hf⟩ := realizes_wordClass unique f
  obtain ⟨H, E, e, hH, hh⟩ := realizes_wordClass unique h
  obtain ⟨K, hK, eqK⟩ := (stack G H _ ⟨G, D, d, rfl, hf⟩
    ⟨H, E, e, rfl, hh⟩).mp (realizes_wordClass unique (f.comp h))
  exact ⟨G, H, K, hG, hH, eqK, hK⟩

theorem exists_juxtaposed_wordClass (f : RibbonWord r s) (h : RibbonWord a b)
    (place : ∀ (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C a b) g,
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
      ((f.tensor h).Realizes g ↔ ∃ K : ColoredRibbonSurface C (r ++ a) (s ++ b),
        IsJuxtaposition G H K ∧ K.isotopyClass = g)) :
    ∃ (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C a b)
      (K : ColoredRibbonSurface C (r ++ a) (s ++ b)), G.isotopyClass = wordClass unique f ∧
      H.isotopyClass = wordClass unique h ∧ K.isotopyClass = wordClass unique (f.tensor h) ∧
      IsJuxtaposition G H K := by
  obtain ⟨G, D, d, hG, hf⟩ := realizes_wordClass unique f
  obtain ⟨H, E, e, hH, hh⟩ := realizes_wordClass unique h
  obtain ⟨K, hK, eqK⟩ := (place G H _ ⟨G, D, d, rfl, hf⟩
    ⟨H, E, e, rfl, hh⟩).mp (realizes_wordClass unique (f.tensor h))
  exact ⟨G, H, K, hG, hH, eqK, hK⟩

end Turaev94.OperatorProofs

namespace Turaev94.OperatorProofs

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [cat : Category.{max u v} (RibbonGraphCat C)]
  (same : ∀ s t, cat.toQuiver.Hom s t = RibbonGraphHom C s t)
  (unique : ∀ (s t : List (SignedColor C)) (w : RibbonWord s t),
    ∃! g : RibbonGraphHom C s t, w.Realizes g)

/-- The arrow in the supplied category represented by a geometric word. -/
noncomputable def wordArrow {s t : RibbonGraphCat C} (w : RibbonWord s t) : cat.toQuiver.Hom s t :=
  cast (same s t).symm (wordClass unique w)

theorem wordArrow_of_realizes {s t : RibbonGraphCat C} {w : RibbonWord s t}
    {g : RibbonGraphHom C s t} (h : w.Realizes g) :
    wordArrow same unique w = cast (same s t).symm g :=
  congrArg _ ((realizes_iff_eq_wordClass unique w g).mp h).symm

variable (cover : ∀ (s t : List (SignedColor C)) (G : ColoredRibbonSurface C s t),
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : SlicedProjection D),
      d.realization = G.isotopyClass)
  (identify : ∀ (s t : List (SignedColor C)) {G H : ColoredRibbonSurface C s t}
    {D : StandardProjection G} {E : StandardProjection H} (d : SlicedProjection D)
    (e : SlicedProjection E), d.realization = e.realization ↔ WordEquiv true d.readWord e.readWord)

/-- Identity tangles and stacks turn the geometric realization map into a presentation
of the category by typed words. -/
noncomputable def presentedArrows
    (identity : ∀ s, cast (same s s).symm (verticalTangle s).val.isotopyClass = cat.id s)
    (stack : ∀ (r s t : List (SignedColor C)) (f : RibbonWord r s) (h : RibbonWord s t)
      (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t) g,
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
      ((f.comp h).Realizes g ↔ ∃ K : ColoredRibbonSurface C r t,
        Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g))
    (comp : ∀ (r s t : RibbonGraphCat C) (G : ColoredRibbonSurface C r s)
      (H : ColoredRibbonSurface C s t) (K : ColoredRibbonSurface C r t),
      Nonempty (StackedRepresentative G H K) → cast (same r t).symm K.isotopyClass =
        cat.comp (cast (same r s).symm G.isotopyClass) (cast (same s t).symm H.isotopyClass)) :
    PresentedArrows C where
  arrow := wordArrow same unique
  surjective {s t} g := by
    obtain ⟨w, hw⟩ := wordClass_surjective unique (cover s t) (cast (same s t) g)
    exact ⟨w, (congrArg (cast (same s t).symm) hw).trans (by simp)⟩
  eq_iff {s t} f h := by
    change cast _ _ = cast _ _ ↔ _
    rw [cast_inj]
    exact wordClass_eq_iff unique (identify s t) f h
  id s := (wordArrow_of_realizes same unique (realizes_vertical s)).trans (identity s)
  comp {r s t} f h := by
    obtain ⟨G, H, K, hG, hH, hK, hL⟩ := exists_stacked_wordClass unique f h (stack r s t f h)
    unfold wordArrow
    exact hG ▸ hH ▸ hK ▸ comp r s t G H K hL

variable [MonoidalCategory (RibbonGraphCat C)]

theorem wordArrow_tensor {r s a b : RibbonGraphCat C} (f : RibbonWord r s) (h : RibbonWord a b)
    (place : ∀ (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C a b) g,
      f.Realizes G.isotopyClass → h.Realizes H.isotopyClass →
      ((f.tensor h).Realizes g ↔ ∃ K : ColoredRibbonSurface C (List.append r a) (List.append s b),
        IsJuxtaposition G H K ∧ K.isotopyClass = g))
    (tensor : ∀ (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C a b)
      (K : ColoredRibbonSurface C (List.append r a) (List.append s b)), IsJuxtaposition G H K →
      HEq (cast (same _ _).symm K.isotopyClass)
        (cast (same r s).symm G.isotopyClass ⊗ₘ cast (same a b).symm H.isotopyClass)) :
    HEq (wordArrow same unique (f.tensor h)) (wordArrow same unique f ⊗ₘ wordArrow same unique h) := by
  obtain ⟨G, H, K, hG, hH, hK, hL⟩ := exists_juxtaposed_wordClass unique f h place
  unfold wordArrow
  exact hG ▸ hH ▸ hK ▸ tensor G H K hL

end Turaev94.OperatorProofs
