/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
import Turaev94.RibbonGraphs.ProjectionProofs.MorseToSliced

/-!
# Simultaneous projections for different surgery colors

A single drawing supplies the geometry for every color assignment. Recolor
the designated annuli, retain the coupons and frames, and slice the same
generic projection. The measured self-writhe counts the same events.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory RibbonGraphs StandardProjection Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {c : Fin m → C}

private def annularColors (G : ColoredRibbonSurface C [] []) (b : Fin G.surface.annuli → C) :=
  {G with annulusColor := b}

private def eventEquiv (G : ColoredRibbonSurface C [] []) (b : Fin G.surface.annuli → C) :
    Event G ≃ Event (annularColors G b) where
  toFun
    | .crossing p q => .crossing p q
    | .minimum p => .minimum p
    | .maximum p => .maximum p
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing p q
    | .minimum p => .minimum p
    | .maximum p => .maximum p
    | .coupon q => .coupon q
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private def withAnnularColors {G : ColoredRibbonSurface C [] []} (D : StandardProjection G)
    (b : Fin G.surface.annuli → C) : StandardProjection (annularColors G b) :=
  {D with}

private theorem generic_annularColors {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    (hg : D.IsGeneric) (b : Fin G.surface.annuli → C) : (withAnnularColors D b).IsGeneric := by
  let e := eventEquiv G b
  have occ (a : Event G) : (e a).Occurs ↔ a.Occurs := by cases a <;> rfl
  have low (a : Event G) : (e a).lower (withAnnularColors D b) = a.lower D := by cases a <;> rfl
  have high (a : Event G) : (e a).upper (withAnnularColors D b) = a.upper D := by cases a <;> rfl
  refine ⟨(hg.finite.image e).subset ?_,?_,hg.critical_extremum,hg.min_nondegenerate,hg.max_nondegenerate⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := e.surjective a
    exact ⟨x,(occ _).mp ha,rfl⟩
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    simp only [occ,high,low,e.injective.ne_iff]
    exact hg.isolated _ _

open scoped Classical in
private theorem sum_writhe {G : ColoredRibbonSurface C [] []} {D : StandardProjection G} (d : D.SlicedProjection)
    (a : Fin G.surface.annuli) :
    annulusWrithe d a = ∑ e ∈ d.slices.events.toFinset, annulusWritheContribution G a e := by
  classical
  have span (e : Event G) : e.lower D ≤ e.upper D := by
    cases e with
    | coupon q => exact (D.frame q).height_pos.le
    | _ => exact le_rfl
  have nodup : d.slices.events.Nodup := d.ordered.imp fun {x y} h eq ↦ by subst y; exact (span x).not_gt h
  exact (List.sum_toFinset _ nodup).symm

/-- Every surgery color assignment has a drawing on exactly the same
surface with the same ambient motion, directed cores, and coupon frames. -/
theorem exists_projection_with_colors (p : ColoredSurgeryProjection P c) (b : Fin m → C) :
    ∃ q : ColoredSurgeryProjection P b, q.whole.surface = p.whole.surface ∧
      q.ambient = p.ambient ∧ q.reparam = p.reparam ∧ HEq q.drawing.frame p.drawing.frame := by
  classical
  let B : Fin p.whole.surface.annuli → C := Sum.elim p.retained.annulusColor b ∘ p.pieces.annuli.symm
  let G := annularColors p.whole B
  let D := withAnnularColors p.drawing B
  obtain ⟨d⟩ := (generic_annularColors p.sliced.generic B).nonempty_slicedProjection
  let parts : AdjoinedAnnuli p.retained G m :=
    {p.pieces with
      annulus_color := fun a ↦ by
        change _ = Sum.elim _ _ (p.pieces.annuli.symm (p.pieces.annuli _))
        rw [Equiv.symm_apply_apply]
        rfl}
  have writhe a : annulusWrithe d a = annulusWrithe p.sliced a := by
    let e := eventEquiv p.whole B
    have occ (x : Event p.whole) : (e x).Occurs ↔ x.Occurs := by cases x <;> rfl
    have events : p.sliced.slices.events.toFinset.map e.toEmbedding = d.slices.events.toFinset := by
      ext x
      obtain ⟨x,rfl⟩ := e.surjective x
      simp [p.sliced.complete,d.complete,occ]
    rw [sum_writhe d a,sum_writhe p.sliced a,← events,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    cases x <;> rfl
  let q : ColoredSurgeryProjection P b :=
    {p with
      whole := G
      drawing := D
      sliced := d
      pieces := parts
      matches_framing := fun i ↦ (writhe _).trans (p.matches_framing i)
      matches_color := fun i ↦ by
        change Sum.elim _ _ (p.pieces.annuli.symm (p.pieces.annuli _)) = _
        rw [Equiv.symm_apply_apply]
        rfl}
  exact ⟨q,rfl,rfl,rfl,HEq.rfl⟩

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
