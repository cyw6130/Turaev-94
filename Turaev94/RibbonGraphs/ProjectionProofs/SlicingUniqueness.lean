/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
import Mathlib.Data.List.Sort

/-!
# Uniqueness of the slicing of a fixed geometric presentation

The image of a flat coupon determines its frame. The strict horizontal ordering
determines each cut context, and the strict height ordering determines the list of
events. Consequently two full slicings of the same parametrized surface read the
same typed word, even if their standard-projection witnesses were chosen separately.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- The corners and depth of a flat coupon are determined by either base interval
together with the height of the opposite base. -/
theorem CouponFrame.Realizes.eq {F H : CouponFrame} {P : Coupon} (hF : F.Realizes P)
    (hH : H.Realizes P) : F = H := by
  have transfer {A B : CouponFrame} (ha : A.Realizes P) (hb : B.Realizes P)
      (e : Base) {x : ℝ} (hx : x ∈ Icc A.left A.right) :
      x ∈ Icc B.left B.right ∧ A.depth = B.depth ∧ A.baseHeight e = B.baseHeight e := by
    have hp : (x, A.depth, A.baseHeight e) ∈ P.base e := (ha.2 e) ▸ ⟨hx, rfl, rfl⟩
    rw [hb.2 e] at hp
    exact hp
  have fl := transfer hF hH .bottom (left_mem_Icc.mpr F.width_pos.le)
  have fr := transfer hF hH .top (right_mem_Icc.mpr F.width_pos.le)
  have hl := transfer hH hF .bottom (left_mem_Icc.mpr H.width_pos.le)
  have hr := transfer hH hF .top (right_mem_Icc.mpr H.width_pos.le)
  have left : F.left = H.left := le_antisymm hl.1.1 fl.1.1
  have right : F.right = H.right := le_antisymm fr.1.2 hr.1.2
  have bottom : F.bottom = H.bottom := fl.2.2
  have top : F.top = H.top := fr.2.2
  have depth := fl.2.1
  cases F
  cases H
  congr

namespace StandardProjection

instance : Subsingleton (StandardProjection G) where
  allEq D E := by
    have hf : D.frame = E.frame := funext fun q ↦ (D.flat q).eq (E.flat q)
    cases D
    cases E
    congr

variable {D : StandardProjection G}

/-- A strictly ordered list is determined by its membership predicate when its keys
take values in a linear order. Equal keys need not imply equal points off the list. -/
private theorem list_eq_of_ordered {α : Type*} {f : α → ℝ} {a b : List α}
    (ha : a.Pairwise (fun p q ↦ f p < f q)) (hb : b.Pairwise (fun p q ↦ f p < f q))
    (hm : ∀ p, p ∈ a ↔ p ∈ b) : a = b := by
  let r (p q : α) := f p < f q
  have : Std.Antisymm r := ⟨fun _ _ h k ↦ (lt_asymm h k).elim⟩
  have : Std.Irrefl r := ⟨fun p ↦ lt_irrefl (f p)⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) ha hb hm

instance {z : ℝ} {R : Set ℝ} : Subsingleton (CutContext G z R) where
  allEq L M := by
    have he := list_eq_of_ordered L.ordered M.ordered fun p ↦
      (L.complete p).trans (M.complete p).symm
    cases L
    cases M
    congr

theorem LocalFeature.event_injective : Function.Injective (LocalFeature.event (G := G)) := by
  intro e f he
  cases e <;> cases f <;> simp_all [LocalFeature.event]

/-- The geometric event identifies the feature and both side contexts of its slice. -/
theorem HorizontalSlice.eq_of_event_eq {S T : HorizontalSlice D}
    (he : S.feature.event = T.feature.event) : S = T := by
  obtain ⟨f, l, r⟩ := S
  obtain ⟨g, l', r'⟩ := T
  obtain rfl : f = g := LocalFeature.event_injective he
  rw [Subsingleton.elim l l', Subsingleton.elim r r']

private theorem Slices.heq_of_events_eq {a b} (S : Slices D a b) :
    ∀ {a' b'} (T : Slices D a' b'), b = b' → S.events = T.events → HEq S T := by
  induction S with
  | vertical a =>
    intro a' b' T htop he
    cases T with
    | vertical => cases htop; rfl
    | step => cases he
  | step L rest ih =>
    intro a' b' T htop he
    cases T with
    | vertical => cases he
    | step M tail =>
      obtain ⟨hm, ht⟩ := List.cons.inj he
      obtain rfl := L.eq_of_event_eq (T := M) hm
      cases htop
      obtain rfl := eq_of_heq (ih tail rfl ht)
      rfl

instance : Subsingleton D.SlicedProjection where
  allEq d e := by
    have order (a : D.SlicedProjection) :
        a.slices.events.Pairwise (fun p q ↦ p.lower D < q.lower D) :=
      a.ordered.imp (fun {p _} h ↦ (p.lower_le_upper D).trans_lt h)
    have he := list_eq_of_ordered (order d) (order e) fun p ↦
      (d.complete p).trans (e.complete p).symm
    have hs := eq_of_heq (d.slices.heq_of_events_eq e.slices rfl he)
    cases d
    cases e
    congr

/-- On a fixed colored surface, every choice of projection and slicing reads the same word. -/
theorem SlicedProjection.readWord_eq {E : StandardProjection G} (d : D.SlicedProjection)
    (e : E.SlicedProjection) : d.readWord = e.readWord := by
  obtain rfl : D = E := Subsingleton.elim _ _
  exact congrArg SlicedProjection.readWord (Subsingleton.elim d e)

end StandardProjection

end Turaev94.RibbonGraphs
