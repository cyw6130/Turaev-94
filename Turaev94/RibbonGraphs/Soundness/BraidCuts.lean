/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BraidCollar

/-!
# Simultaneous full-width product collars in a horizontal braid

Use disjoint height windows around finitely many cuts. The moving intervals
stay at their original heights throughout the deformation. Consequently
straightening in one window preserves the product collars in all the others.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BraidStrips

open Set Filter
open scoped Topology

noncomputable section

/-- Straighten any finite set of cuts simultaneously, prescribing the ordering of the
vertical intervals independently at every cut. -/
theorem exists_isotopy_vertical_at_cuts {n : ℕ} (B : BraidStrips n) {ι : Type*}
    (cuts : Finset ι) (a c b : ι → ℝ) (slot : ι → Equiv.Perm (Fin n))
    (inside : ∀ j ∈ cuts, 0 < a j ∧ a j < c j ∧ c j < b j ∧ b j < 1)
    (disj : ∀ j ∈ cuts, ∀ k ∈ cuts, j ≠ k → Disjoint (Ioo (a j) (b j)) (Ioo (a k) (b k))) :
    ∃ I : AmbientIsotopy, I.Collared ∧
      (∀ τ p, (∀ j ∈ cuts, p.2.2 ∉ Ioo (a j) (b j)) → I.forward (τ,p) = p) ∧
      (∀ τ p, (I.forward (τ,p)).2.2 = p.2.2) ∧
      ∀ j ∈ cuts, ∀ᶠ z in 𝓝 (c j), ∀ i u, u ∈ Icc 0 1 →
        I.endpoint (shiftedParam i (B.horizontal i) (B.depth i) (u,z)) =
          rectangleParam (slot j i) (u,z) := by
  classical
  induction cuts using Finset.induction_on with
  | empty =>
    exact ⟨AmbientIsotopy.refl,⟨1,zero_lt_one,fun _ _ ↦ rfl⟩,fun _ _ _ ↦ rfl,
      fun _ _ ↦ rfl,fun j h ↦ (Finset.notMem_empty j h).elim⟩
  | @insert j cuts fresh ih =>
    have sub := Finset.subset_insert j cuts
    have atj := Finset.mem_insert_self j cuts
    obtain ⟨I,hI,offI,zI,prodI⟩ := ih (fun k hk ↦ inside k (sub hk))
      (fun k hk l hl ↦ disj k (sub hk) l (sub hl))
    obtain ⟨ha,hac,hcb,hb⟩ := inside j atj
    obtain ⟨J,hJ,offJ,zJ,prodJ⟩ := B.exists_isotopy_vertical_at_cut ha hac hcb hb (slot j)
    have sep (k) (hk : k ∈ cuts) := disjoint_left.mp
      (disj j atj k (sub hk) (fun eq ↦ fresh (eq ▸ hk)))
    obtain ⟨δ,hδ,fixI⟩ := hI
    obtain ⟨ε,hε,fixJ⟩ := hJ
    refine ⟨I.trans J,⟨min δ ε,lt_min hδ hε,?_⟩,?_,fun τ p ↦ (zJ τ _).trans (zI τ p),?_⟩
    · intro p hp
      change J.endpoint (I.endpoint p) = p
      have side {d : ℝ} (hd : min δ ε ≤ d) : p.2.2 < d ∨ 1-d < p.2.2 :=
        hp.imp (fun h ↦ h.trans_le hd) (fun h ↦ lt_of_le_of_lt (sub_le_sub_left hd _) h)
      rw [fixI p (side (min_le_left ..)),fixJ p (side (min_le_right ..))]
    · intro τ p ho
      change J.forward (τ,I.forward (τ,p)) = p
      rw [offI τ p (fun k hk ↦ ho k (sub hk)),offJ τ p (ho j atj)]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkc
      · filter_upwards [prodJ,Ioo_mem_nhds hac hcb] with z straight hz
        intro i u hu
        change J.endpoint (I.forward (1,_)) = _
        rw [offI 1 _ (fun k hk ↦ by rw [shiftedParam_apply]; exact sep k hk hz)]
        exact straight i u hu
      · obtain ⟨_,hak,hkb,_⟩ := inside k (sub hkc)
        filter_upwards [prodI k hkc,Ioo_mem_nhds hak hkb] with z straight hz
        intro i u hu
        change J.forward (1,I.endpoint _) = _
        rw [straight i u hu]
        apply offJ
        rw [rectangleParam_apply]
        exact fun hj ↦ sep k hkc hj hz

end

end Turaev94.RibbonGraphs.BraidStrips
