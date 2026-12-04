/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# Uniqueness of a complete slicing of a fixed drawing

The two coupon bases determine their planar frame. The order of the actual
events and the left-to-right orders of the branches in a cut determine every
slice, including its signed colors. Consequently both the writhe and the
categorical evaluation are independent of slicing a fixed embedded lift.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set StandardProjection

private theorem frame_bounds {A B : CouponFrame} {P : Coupon}
    (ha : A.Realizes P) (hb : B.Realizes P) (e : Base) :
    B.left ≤ A.left ∧ A.right ≤ B.right ∧ A.depth = B.depth ∧ A.baseHeight e = B.baseHeight e := by
  have mem (x : ℝ) (hx : x ∈ Icc A.left A.right) :
      (x,A.depth,A.baseHeight e) ∈ P.base e := by
    rw [ha.2 e]
    exact ⟨hx,rfl,rfl⟩
  have hl := mem A.left ⟨le_rfl,A.width_pos.le⟩
  have hr := mem A.right ⟨A.width_pos.le,le_rfl⟩
  rw [hb.2 e] at hl hr
  exact ⟨hl.1.1,hr.1.2,hl.2⟩

private theorem frame_eq {A B : CouponFrame} {P : Coupon}
    (ha : A.Realizes P) (hb : B.Realizes P) : A = B := by
  obtain ⟨hl,hr,hd,hb₁⟩ := frame_bounds ha hb .bottom
  obtain ⟨hl',hr',_⟩ := frame_bounds hb ha .bottom
  have he : A.left = B.left := le_antisymm hl' hl
  have hf : A.right = B.right := le_antisymm hr hr'
  have hbottom : A.bottom = B.bottom := hb₁
  have htop : A.top = B.top := (frame_bounds ha hb .top).2.2.2
  cases A
  cases B
  congr

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

namespace StandardProjection

private theorem drawing_eq (D E : StandardProjection G) : D = E := by
  have hf : D.frame = E.frame := funext fun q ↦ frame_eq (D.flat q) (E.flat q)
  cases D
  cases E
  congr

private theorem ordered_eq {α : Type*} {l r : List α} {f : α → ℝ}
    (hl : l.Pairwise fun a b ↦ f a < f b) (hr : r.Pairwise fun a b ↦ f a < f b)
    (hm : ∀ x, x ∈ l ↔ x ∈ r) : l = r := by
  have nodup {l : List α} (h : l.Pairwise fun a b ↦ f a < f b) : l.Nodup :=
    h.imp fun {a b} hab he ↦ by subst b; exact lt_irrefl _ hab
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ (lt_asymm hab hba).elim) hl hr
    ((List.perm_ext_iff_of_nodup (nodup hl) (nodup hr)).2 hm)

private theorem context_eq {z : ℝ} {R : Set ℝ} (L M : CutContext G z R) : L = M := by
  have hp := ordered_eq L.ordered M.ordered fun x ↦ (L.complete x).trans (M.complete x).symm
  cases L
  cases M
  congr

private theorem slice_eq_of_event_eq {D : StandardProjection G} {S T : HorizontalSlice D}
    (h : S.feature.event = T.feature.event) : S = T := by
  have inj : Function.Injective (LocalFeature.event (G := G)) := by
    intro x y he
    cases x <;> cases y <;> cases he <;> rfl
  obtain ⟨x,l,r⟩ := S
  obtain ⟨y,l',r'⟩ := T
  obtain rfl : x = y := inj h
  cases context_eq l l'
  cases context_eq r r'
  rfl

private theorem slices_heq_of_events_eq {D : StandardProjection G} {a b : List (SignedColor C)}
    (d : Slices D a b) : ∀ {a'} (e : Slices D a' b), d.events = e.events → HEq d e := by
  induction d with
  | vertical =>
    intro a' e he
    cases e with
    | vertical => rfl
    | step => cases he
  | step S rest ih =>
    intro a' e he
    cases e with
    | vertical => cases he
    | step T tail =>
      obtain ⟨h,hs⟩ := List.cons.inj he
      cases slice_eq_of_event_eq h
      cases eq_of_heq (ih tail hs)
      rfl

/-- A fixed standard-position colored lift admits at most one complete slicing,
including the frame and event data of its drawing. -/
theorem slicedProjection_heq {D E : StandardProjection G}
    (d : D.SlicedProjection) (e : E.SlicedProjection) : HEq d e := by
  cases drawing_eq D E
  have span (a : Event G) : a.lower D ≤ a.upper D := by
    cases a with
    | coupon q => exact (D.frame q).height_pos.le
    | _ => exact le_rfl
  have ordered {l : List (Event G)} (h : l.Pairwise fun a b ↦ a.upper D < b.lower D) :
      l.Pairwise fun a b ↦ a.lower D < b.lower D := h.imp fun {a b} hab ↦ (span a).trans_lt hab
  have h := ordered_eq (ordered d.ordered) (ordered e.ordered) fun x ↦
    (d.complete x).trans (e.complete x).symm
  have hs := eq_of_heq (slices_heq_of_events_eq d.slices e.slices h)
  cases d
  cases e
  cases hs
  rfl

end StandardProjection

end Turaev94.RibbonGraphs

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Self-writhe is independent of the certificate of slicing a fixed colored surface. -/
theorem annulusWrithe_eq {G : ColoredRibbonSurface C [] []} {D E : StandardProjection G}
    (d : D.SlicedProjection) (e : E.SlicedProjection) (a : Fin G.surface.annuli) :
    annulusWrithe d a = annulusWrithe e a := by
  cases StandardProjection.drawing_eq D E
  cases eq_of_heq (slicedProjection_heq d e)
  rfl

/-- Surgery projections with the very same embedded colored surface have the same scalar. -/
theorem ColoredSurgeryProjection.value_eq_of_whole_eq {K I : Type*} [CommRing K]
    [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] (F : TuraevColors K C I)
    {m n : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C n} {c : Fin m → C} {b : Fin n → C}
    (p : ColoredSurgeryProjection P c) (q : ColoredSurgeryProjection Q b) (h : p.whole = q.whole) :
    p.value F = q.value F := by
  have words {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G} {E : StandardProjection H}
      (d : D.SlicedProjection) (e : E.SlicedProjection) (he : G = H) : d.readWord = e.readWord := by
    cases he
    cases StandardProjection.drawing_eq D E
    cases eq_of_heq (slicedProjection_heq d e)
    rfl
  unfold ColoredSurgeryProjection.value SlicedProjection.evalDiagram
  rw [words p.sliced q.sliced h]

end Turaev94.KirbyCalculus
