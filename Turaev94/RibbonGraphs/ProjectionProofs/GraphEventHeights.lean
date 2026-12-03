/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsPoints
import Turaev94.RibbonGraphs.ProjectionProofs.CutAssembly
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Separating point events between coupon intervals

A bump supported in the complementary horizontal strips separates point
heights without moving any frame. Injectivity of the ambient endpoint keeps
the marked points in the complement of the reserved coupon heights.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

def Event.moveEquiv (I : AmbientIsotopy) (fix : I.FixesCollars) :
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

/-- Separate all point events relative to disjoint coupon height intervals
that already avoid the point events. -/
theorem exists_isGeneric_of_morse_off_coupon_intervals (D : StandardProjection G)
    (frames : Pairwise fun i j ↦ Disjoint (Icc (D.frame i).bottom (D.frame i).top)
      (Icc (D.frame j).bottom (D.frame j).top))
    (away : ∀ (v : Event G) (hp : v.IsPoint), v.Occurs → ∀ q,
      (v.pointLocation hp).2 ∉ Icc (D.frame q).bottom (D.frame q).top)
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
  have minCrit {p : P.CorePoint} (h : (Event.minimum p).Occurs) : (P.tangent p).2 = 0 :=
    (P.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero
  have maxCrit {p : P.CorePoint} (h : (Event.maximum p).Occurs) : (P.tangent p).2 = 0 :=
    (P.deriv_heightFunction p).symm.trans h.2.deriv_eq_zero
  have finiteEvents : {e : Event G | e.IsPoint ∧ e.Occurs}.Finite := by
    apply (((D.finite_overcrossings.image (fun pq ↦ Event.crossing pq.1 pq.2)).union
      (finite.image Event.minimum)).union (finite.image Event.maximum)).subset
    intro e he
    cases e with
    | crossing p q => exact Or.inl (.inl ⟨(p,q),he.2,rfl⟩)
    | minimum p => exact Or.inl (.inr ⟨p,minCrit he.2,rfl⟩)
    | maximum p => exact Or.inr ⟨p,maxCrit he.2,rfl⟩
    | coupon q => exact he.1.elim
  let A := {e : Event G // e.IsPoint ∧ e.Occurs}
  let : Fintype A := finiteEvents.fintype
  let index := Fintype.equivFin A
  let pt (v : A) := v.val.pointLocation v.property.1
  let c i := pt (index.symm i)
  have inj : Injective c := fun _ _ h ↦ index.symm.injective (Subtype.ext
    (Event.pointLocation_injective D reg mn mx _ _ (index.symm _).property.2 (index.symm _).property.2 h))
  have mark (v : Event G) (hp : v.IsPoint) (hv : v.Occurs) : v.pointLocation hp ∈ range c :=
    ⟨index ⟨v,hp,hv⟩,congrArg pt (index.symm_apply_apply _)⟩
  let bands := ⋃ q, Icc (D.frame q).bottom (D.frame q).top
  let U := (univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 \ bands)
  have op : IsOpen U := isOpen_univ.prod (isOpen_Ioo.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc))
  have mem (i) : c i ∈ U := by
    let v := index.symm i
    refine ⟨mem_univ _,?_,fun hit ↦ ?_⟩
    · change (pt v).2 ∈ Ioo 0 1
      obtain ⟨e,hp,he⟩ := v
      cases e with
      | coupon q => exact hp.elim
      | crossing p q => exact P.core_height_interior (D.interior_crossings p q he).1
      | minimum p | maximum p => exact P.core_height_interior he.1
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hit
      exact away v.val v.property.1 v.property.2 q hq
  obtain ⟨I,fix,E,m,frame,classEq,fixed,heights,loc,cross,dz,extrema⟩ :=
    D.exists_standardProjection_separating_heights c inj op mem
      (fun _ h ↦ h.2.1) (fun q ↦ disjoint_left.mpr fun _ hu hq ↦ hu.2.2 (mem_iUnion.mpr ⟨q,hq.2⟩))
      (fun p hp ↦ (crit p hp).elim (mark (.minimum p) trivial) (mark (.maximum p) trivial))
      (fun p q h ↦ mark (.crossing p q) trivial h)
  let H := G.moved I fix
  let e := P.movedCorePoints I fix
  let F := Event.moveEquiv (G := G) I fix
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
    | coupon q => rfl
  have bounds (v : Event G) (hp : v.IsPoint) :
      (F v).lower E = (m (v.pointLocation hp)).2 ∧ (F v).upper E = (m (v.pointLocation hp)).2 := by
    cases v with
    | crossing p _ | minimum p | maximum p =>
      have hz := congrArg Prod.snd (loc p)
      exact ⟨hz,hz⟩
    | coupon => exact hp.elim
  have movedIn (v : Event G) (hp : v.IsPoint) (hv : v.Occurs) : m (v.pointLocation hp) ∈ U := by
    obtain ⟨i,hi⟩ := mark v hp hv
    have old := hi ▸ mem i
    have stays (p : P.CorePoint) (inU : P.location p ∈ U) : m (P.location p) ∈ U := by
      let x := P.coreCurve p.1 p.2.val
      have slabx := P.in_slab x (P.core_mem_support p)
      have pic : picture (I.endpoint x) = m (P.location p) := by
        obtain ⟨b | j,u⟩ := p
        · exact loc ⟨.inl b,u⟩
        · exact loc ⟨.inr j,u⟩
      by_contra out
      have no : picture (I.endpoint x) ∉ U := pic ▸ out
      have eq := I.leftInvOn_endpoint.injOn slabx (I.endpoint_mapsTo slabx) (fixed 1 _ no).symm
      exact no (eq ▸ inU)
    cases v with
    | crossing p _ | minimum p | maximum p => exact stays p old
    | coupon => exact hp.elim
  have allFinite : {v : Event G | v.Occurs}.Finite := (finiteEvents.union (finite_range Event.coupon)).subset
    (fun v hv ↦ by cases v <;> first | exact Or.inl ⟨trivial,hv⟩ | exact Or.inr ⟨_,rfl⟩)
  refine ⟨H,E,classEq,⟨(allFinite.image F).subset ?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    obtain ⟨v,rfl⟩ := F.surjective v
    exact ⟨v,(occurs v).mp hv,rfl⟩
  · intro v w hv hw hn
    obtain ⟨v,rfl⟩ := F.surjective v
    obtain ⟨w,rfl⟩ := F.surjective w
    have coupon_or (u : Event G) : u.IsPoint ∨ ∃ q, u = .coupon q := by
      cases u <;> first | exact Or.inl trivial | exact Or.inr ⟨_,rfl⟩
    have sep {u : Event G} (hu : u.IsPoint) (ho : u.Occurs) (q : Fin P.coupons) :
        (F u).upper E < (E.frame q).bottom ∨ (E.frame q).top < (F u).lower E := by
      rw [(bounds u hu).1,(bounds u hu).2,frame]
      have off := (movedIn u hu ho).2.2
      by_contra! bad
      exact off (mem_iUnion.mpr ⟨q,bad⟩)
    rcases coupon_or v with vp | ⟨i,rfl⟩ <;> rcases coupon_or w with wp | ⟨j,rfl⟩
    · let i := index ⟨v,vp,(occurs v).mp hv⟩
      let j := index ⟨w,wp,(occurs w).mp hw⟩
      have hei : c i = v.pointLocation vp := congrArg pt (index.symm_apply_apply _)
      have hej : c j = w.pointLocation wp := congrArg pt (index.symm_apply_apply _)
      rw [(bounds v vp).1,(bounds v vp).2,(bounds w wp).1,(bounds w wp).2,← hei,← hej]
      exact lt_or_gt_of_ne fun h ↦ hn (congrArg F (congrArg Subtype.val (index.injective (heights h))))
    · exact sep vp ((occurs v).mp hv) j
    · exact (sep wp ((occurs w).mp hw) i).symm
    · change (E.frame i).top < (E.frame j).bottom ∨ (E.frame j).top < (E.frame i).bottom
      rw [frame]
      have ds := frames (fun eq ↦ hn (congrArg (fun k ↦ F (.coupon k)) eq))
      by_contra! bad
      let h := max (D.frame i).bottom (D.frame j).bottom
      have hi : h ∈ Icc (D.frame i).bottom (D.frame i).top :=
        ⟨le_max_left ..,max_le (D.frame i).height_pos.le bad.1⟩
      exact disjoint_left.mp ds hi ⟨le_max_right ..,max_le bad.2 (D.frame j).height_pos.le⟩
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
