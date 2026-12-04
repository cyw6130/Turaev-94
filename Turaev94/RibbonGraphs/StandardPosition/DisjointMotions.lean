/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CouponContacts
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection

/-!
# Ambient motions in disjoint open subsets of the slab

A finite collection of local isotopies has a composite with the original
endpoint germs on each open subset. Compact support away from coupon columns
preserves their exact contacts with the core diagram.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology

/-- Compose motions on disjoint open sets, preserving their endpoint germs. -/
theorem AmbientIsotopy.exists_disjoint_composite {ι : Type*} [Fintype ι]
    (I : ι → AmbientIsotopy) (K U : ι → Set Space) (sub : ∀ i, K i ⊆ U i)
    (op : ∀ i, IsOpen (U i)) (sl : ∀ i, U i ⊆ slab)
    (dis : Pairwise fun i j ↦ Disjoint (U i) (U j)) (off : ∀ i x, x ∉ K i → (I i).endpoint x = x) :
    ∃ J : AmbientIsotopy, (∀ i x, x ∈ U i → J.endpoint =ᶠ[𝓝 x] (I i).endpoint) ∧
      ∀ x, x ∉ ⋃ i, K i → J.endpoint x = x := by
  classical
  have stay (i) : MapsTo (I i).endpoint (U i) (U i) := by
    intro x hx
    by_contra hy
    have h := off i _ (fun h ↦ hy (sub i h))
    have eq := (I i).leftInvOn_endpoint.injOn ((I i).maps_slab 1 ⟨zero_le_one,le_rfl⟩ (sl i hx)) (sl i hx) h
    change (I i).endpoint x = x at eq
    exact hy (show (I i).endpoint x ∈ U i by rw [eq]; exact hx)
  have aux (S : Finset ι) : ∃ J : AmbientIsotopy, (∀ i ∈ S, EqOn J.endpoint (I i).endpoint (U i)) ∧
      ∀ x, (∀ i ∈ S, x ∉ K i) → J.endpoint x = x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨.refl,by simp,fun _ _ ↦ rfl⟩
    | @insert i S hi ih =>
      obtain ⟨J,agree,fix⟩ := ih
      refine ⟨J.trans (I i),?_,?_⟩
      · intro j hj x hx
        change (I i).endpoint (J.endpoint x) = _
        rcases Finset.mem_insert.mp hj with rfl|mem
        · rw [fix x fun m hm hk ↦ disjoint_left.mp (dis (show j ≠ m by rintro rfl; exact hi hm)) hx (sub m hk)]
        · rw [agree j mem hx]
          exact off _ _ (fun hk ↦ disjoint_left.mp (dis (show j ≠ i by intro e; exact hi (e ▸ mem))) (stay j hx) (sub i hk))
      · intro x hx
        change (I i).endpoint (J.endpoint x) = x
        rw [fix x fun j hj ↦ hx j (Finset.mem_insert_of_mem hj),off i x (hx i (Finset.mem_insert_self ..))]
  obtain ⟨J,agree,fix⟩ := aux Finset.univ
  exact ⟨J,fun i _ hx ↦ Filter.mem_of_superset ((op i).mem_nhds hx) (fun _ hy ↦ agree i (Finset.mem_univ _) hy),
    fun x hx ↦ fix x fun i _ hk ↦ hx (mem_iUnion.mpr ⟨i,hk⟩)⟩

/-- Compactly supported motion away from the coupon columns preserves the
realizing frames, coupon orientations and exact projected contacts. -/
theorem RibbonSurface.moved_frames_of_support {k l : ℕ} (G : RibbonSurface k l)
    (F : Fin G.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.coupon i))
    (black : ∀ i, (G.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.location p ∈ (F i).rectangle ↔ G.AttachedAt p i)
    (I : AmbientIsotopy) {K : Set Space} (cp : IsCompact K)
    (inside : ∀ x ∈ K, x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, picture x ∉ (F i).rectangle)
    (off : ∀ x ∉ K, I.endpoint x = x) :
    ∃ hi : I.FixesCollars, (∀ i, (F i).Realizes ((G.moved I hi).coupon i) ∧
      ((G.moved I hi).coupon i).IsBlackboard) ∧
      ∀ p i, (G.moved I hi).location p ∈ (F i).rectangle ↔ (G.moved I hi).AttachedAt p i := by
  let hi := AmbientIsotopy.fixesCollars_of_eqOn_compl cp (fun x hx ↦ (inside x hx).1) (fun x _ ↦ off x)
  refine ⟨hi,?_,?_⟩
  · intro i
    apply G.coupon_moved_of_fixed_germ I hi i (flat i) (black i)
    intro x hx
    have hr := ((flat i).1 ▸ hx).1
    filter_upwards [cp.isClosed.isOpen_compl.mem_nhds (fun h ↦ (inside x h).2 i hr)] with y hy
    exact off y hy
  · intro p i
    let e := G.movedCorePoints I hi
    obtain ⟨v,rfl⟩ := e.surjective p
    let x := G.coreCurve v.1 v.2.val
    have loc : (G.moved I hi).location (e v) = picture (I.endpoint x) := by
      obtain ⟨b|j,u⟩ := v <;> rfl
    have att : (G.moved I hi).AttachedAt (e v) i ↔ G.AttachedAt v i := by
      obtain ⟨b|j,u⟩ := v <;> rfl
    rw [loc,att,← contacts]
    have stay (y : Space) (hy : picture y ∈ (F i).rectangle) : I.endpoint y = y :=
      off _ (fun h ↦ (inside _ h).2 i hy)
    have hx := G.in_slab x (G.core_mem_support v)
    constructor
    · intro hy
      have h := I.leftInvOn_endpoint.injOn (I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ hx) hx (stay _ hy)
      exact (congrArg (fun y ↦ picture y ∈ (F i).rectangle) h).mp hy
    · intro hy
      rwa [stay x hy]

end Turaev94.RibbonGraphs
