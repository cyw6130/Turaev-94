/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Turaev94.RibbonGraphs.ProjectionProofs.PointEventLocations
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Isolated heights on a Morse tangle diagram

Starting with a standard projection of a tangle, finitely many nondegenerate
height extrema and crossings at regular heights suffice to obtain generic
event heights by ambient isotopy. The moving core parameters and the occurring
events correspond on the two representatives.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

private def movedEventEquiv (I : AmbientIsotopy) (fix : I.FixesCollars) :
    Event G ≃ Event (G.moved I fix) where
  toFun
    | .crossing p q => .crossing (G.surface.movedCorePoints I fix p) (G.surface.movedCorePoints I fix q)
    | .minimum p => .minimum (G.surface.movedCorePoints I fix p)
    | .maximum p => .maximum (G.surface.movedCorePoints I fix p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((G.surface.movedCorePoints I fix).symm p) ((G.surface.movedCorePoints I fix).symm q)
    | .minimum p => .minimum ((G.surface.movedCorePoints I fix).symm p)
    | .maximum p => .maximum ((G.surface.movedCorePoints I fix).symm p)
    | .coupon q => .coupon q
  left_inv := by rintro (⟨p,q⟩ | p | p | q) <;> simp
  right_inv := by
    rintro (⟨p,q⟩ | p | p | q)
    · exact congrArg₂ Event.crossing ((G.surface.movedCorePoints I fix).apply_symm_apply p)
        ((G.surface.movedCorePoints I fix).apply_symm_apply q)
    · exact congrArg Event.minimum ((G.surface.movedCorePoints I fix).apply_symm_apply p)
    · exact congrArg Event.maximum ((G.surface.movedCorePoints I fix).apply_symm_apply p)
    · rfl

/-- A coupon-free standard projection with Morse cores and height-regular crossings
can be put in generic position while preserving its colored isotopy class. -/
theorem exists_isGeneric_of_couponFree_morse (D : StandardProjection G) (free : G.surface.coupons = 0)
    (reg : ∀ p q, G.surface.Overcrossing p q → (G.surface.tangent p).2 ≠ 0 ∧ (G.surface.tangent q).2 ≠ 0)
    (finite : {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}.Finite)
    (crit : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs)
    (mn : ∀ p : G.surface.CorePoint, (Event.minimum p).Occurs →
      0 < deriv (deriv (G.surface.heightFunction p.1)) p.2.val)
    (mx : ∀ p : G.surface.CorePoint, (Event.maximum p).Occurs →
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val < 0) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H), H.isotopyClass = G.isotopyClass ∧ E.IsGeneric := by
  classical
  let P := G.surface
  let empty : IsEmpty (Fin P.coupons) := ⟨fun q ↦ (Nat.not_lt_zero _ (q.isLt.trans_eq free))⟩
  have minCrit {p : P.CorePoint} (h : (Event.minimum p).Occurs) : (P.tangent p).2 = 0 :=
    (P.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero
  have maxCrit {p : P.CorePoint} (h : (Event.maximum p).Occurs) : (P.tangent p).2 = 0 :=
    (P.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero
  have finiteEvents : {e : Event G | e.Occurs}.Finite := by
    apply (((D.finite_overcrossings.image (fun pq ↦ Event.crossing pq.1 pq.2)).union
      (finite.image Event.minimum)).union (finite.image Event.maximum)).subset
    intro e he
    cases e with
    | crossing p q => exact Or.inl (.inl ⟨(p,q),he,rfl⟩)
    | minimum p => exact Or.inl (.inr ⟨p,minCrit he,rfl⟩)
    | maximum p => exact Or.inr ⟨p,maxCrit he,rfl⟩
    | coupon q => exact (empty.false q).elim
  let A := {e : Event G // e.Occurs}
  let : Fintype A := finiteEvents.fintype
  let index := Fintype.equivFin A
  let c i := (index.symm i).val.tangleLocation empty
  have inj : Injective c := fun _ _ h ↦ index.symm.injective (Subtype.ext
    (Event.tangleLocation_injOn D empty reg mn mx (index.symm _).property (index.symm _).property h))
  have mark (e : Event G) (he : e.Occurs) : e.tangleLocation empty ∈ range c :=
    ⟨index ⟨e,he⟩,congrArg (fun j : A ↦ j.val.tangleLocation empty) (index.symm_apply_apply _)⟩
  let U := (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1
  have mem (i) : c i ∈ U := by
    let j := index.symm i
    change j.val.tangleLocation empty ∈ U
    have h := j.property
    cases he : j.val with
    | coupon q => exact (empty.false q).elim
    | crossing p q =>
      rw [he] at h
      exact ⟨mem_univ _,P.core_height_interior (D.interior_crossings _ _ h).1⟩
    | minimum p | maximum p =>
      rw [he] at h
      exact ⟨mem_univ _,P.core_height_interior h.1⟩
  obtain ⟨I,fix,E,m,_,classEq,_,heights,loc,cross,dz,extrema⟩ :=
    D.exists_standardProjection_separating_heights c inj (isOpen_univ.prod isOpen_Ioo) mem
      (fun _ h ↦ h.2) (fun q ↦ (empty.false q).elim)
      (fun p hp ↦ (crit p hp).elim (mark (.minimum p)) (mark (.maximum p)))
      (fun p q h ↦ mark (.crossing p q) h)
  let H := G.moved I fix
  let e := P.movedCorePoints I fix
  let F := movedEventEquiv (G := G) I fix
  have interior (v : P.CorePoint) : H.surface.InteriorParameter (e v) ↔ P.InteriorParameter v := by
    obtain ⟨b | j,u⟩ := v <;> rfl
  have minEq (p : P.CorePoint) : (Event.minimum (G := H) (e p)).Occurs ↔ (Event.minimum p).Occurs := by
    by_cases h : (P.tangent p).2 = 0
    · have eq := (extrema p h).1
      obtain ⟨b | j,u⟩ := p <;> exact (interior _).and eq
    · refine iff_of_false (fun hp ↦ h ((dz p).mp ?_)) (fun hp ↦ h (minCrit hp))
      exact (H.surface.deriv_heightFunction (e p)).symm.trans hp.2.deriv_eq_zero
  have maxEq (p : P.CorePoint) : (Event.maximum (G := H) (e p)).Occurs ↔ (Event.maximum p).Occurs := by
    by_cases h : (P.tangent p).2 = 0
    · have eq := (extrema p h).2.1
      obtain ⟨b | j,u⟩ := p <;> exact (interior _).and eq
    · refine iff_of_false (fun hp ↦ h ((dz p).mp ?_)) (fun hp ↦ h (maxCrit hp))
      exact (H.surface.deriv_heightFunction (e p)).symm.trans hp.2.deriv_eq_zero
  have occurs (v : Event G) : (F v).Occurs ↔ v.Occurs := by
    cases v with
    | crossing p q => exact cross p q
    | minimum p => exact minEq p
    | maximum p => exact maxEq p
    | coupon q => exact (empty.false q).elim
  have bounds (v : Event G) :
      (F v).lower E = (m (v.tangleLocation empty)).2 ∧ (F v).upper E = (m (v.tangleLocation empty)).2 := by
    cases v with
    | crossing p _ | minimum p | maximum p =>
      have hz := congrArg Prod.snd (loc p)
      exact ⟨hz,hz⟩
    | coupon q => exact (empty.false q).elim
  refine ⟨H,E,classEq,⟨(finiteEvents.image F).subset ?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    obtain ⟨v,rfl⟩ := F.surjective v
    exact ⟨v,(occurs v).mp hv,rfl⟩
  · intro v w hv hw hn
    obtain ⟨v,rfl⟩ := F.surjective v
    obtain ⟨w,rfl⟩ := F.surjective w
    let i := index ⟨v,(occurs v).mp hv⟩
    let j := index ⟨w,(occurs w).mp hw⟩
    have hei : c i = v.tangleLocation empty := congrArg (fun u : A ↦ u.val.tangleLocation empty) (index.symm_apply_apply _)
    have hej : c j = w.tangleLocation empty := congrArg (fun u : A ↦ u.val.tangleLocation empty) (index.symm_apply_apply _)
    rw [(bounds v).1,(bounds v).2,(bounds w).1,(bounds w).2,← hei,← hej]
    apply lt_or_gt_of_ne
    intro h
    exact hn (congrArg F (congrArg Subtype.val (index.injective (heights h))))
  · intro v hv
    obtain ⟨p,rfl⟩ := e.surjective v
    exact (crit p ((dz p).mp hv)).imp (minEq p).mpr (maxEq p).mpr
  · intro v hv
    obtain ⟨p,rfl⟩ := e.surjective v
    have hp := (minEq p).mp hv
    have eq := (extrema p (minCrit hp)).2.2
    obtain ⟨b | j,u⟩ := p <;> exact eq ▸ mn _ hp
  · intro v hv
    obtain ⟨p,rfl⟩ := e.surjective v
    have hp := (maxEq p).mp hv
    have eq := (extrema p (maxCrit hp)).2.2
    obtain ⟨b | j,u⟩ := p <;> exact eq ▸ mx _ hp

end Turaev94.RibbonGraphs.StandardProjection
