/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Regular arcs for local changes of the blackboard framing

Each component has a point with a singleton projected fiber. Arbitrarily
short parameter intervals about it can be isolated from the rest of the
projected link and all its crossings. In space the corresponding ball also
misses the fixed ribbon graph.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Real Set RibbonGraphs Metric Topology

namespace FramedLinkDiagram

/-- Away from the finitely many crossing parameters, every spatial component
has a regular projected point with just one preimage on the entire link. -/
theorem exists_unique_projected_parameter {m : ℕ} (L : FramedLinkDiagram m) (i : Fin m) :
    ∃ θ ∈ Ioo (0 : ℝ) (2*π), ∀ a : LinkParameter m, L.projected a = L.plane i θ →
      a.1 = i ∧ (a.2 : ℝ) = θ := by
  let over (p : LinkParameter m × LinkParameter m) : ℝ := p.1.2.val
  let under (p : LinkParameter m × LinkParameter m) : ℝ := p.2.2.val
  obtain ⟨θ,hθ,hfree⟩ := (Set.Ioo_infinite two_pi_pos).exists_notMem_finite
    ((L.finite_crossings.image over).union (L.finite_crossings.image under))
  let b : LinkParameter m := (i,⟨θ,hθ.1.le,hθ.2⟩)
  refine ⟨θ,hθ, fun a he ↦ ?_⟩
  change L.projected a = L.projected b at he
  rcases lt_trichotomy (L.depth a.1 a.2) (L.depth b.1 b.2) with lt | eq | gt
  · exact (hfree (Or.inl ⟨(b,a),⟨he.symm,lt⟩,rfl⟩)).elim
  · have hl : L.lifted a = L.lifted b := by unfold LinkProjection.lifted; rw [he,eq]
    have e := L.embedded hl
    exact ⟨congrArg Prod.fst e,congrArg (fun x : LinkParameter m ↦ x.2.val) e⟩
  · exact (hfree (Or.inr ⟨(a,b),⟨he,gt⟩,rfl⟩)).elim

end FramedLinkDiagram

/-- A crossing-free picture disk singles out a short arc inside any prescribed
open parameter interval about the chosen angle. A ball of the same radius in
space is disjoint from the fixed graph. -/
theorem SurgeryPair.exists_isolated_regular_arc {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) (i : Fin m) :
    ∃ θ ∈ Ioo (0 : ℝ) (2*π), ∀ V : Set ℝ, IsOpen V → θ ∈ V →
      ∃ r > 0, Disjoint (closedBall (P.link.curve i θ) r) P.graph.surface.support ∧
        (∀ a : LinkParameter m, P.link.projected a ∈ closedBall (P.link.plane i θ) r →
          a.1 = i ∧ (a.2 : ℝ) ∈ V) ∧
        ∀ p ∈ P.link.crossings, P.link.projected p.1 ∉ closedBall (P.link.plane i θ) r := by
  let L := P.link
  obtain ⟨θ,hθ,huniq⟩ := L.exists_unique_projected_parameter i
  refine ⟨θ,hθ,fun V hV hθV ↦ ?_⟩
  let domain (j : Fin m) := if j = i then Icc (0 : ℝ) (2*π) \ V else Icc 0 (2*π)
  let outside := ⋃ j, L.plane j '' domain j
  let bad := outside ∪ (fun p : LinkParameter m × LinkParameter m ↦ L.projected p.1) '' L.crossings
  have compact (j : Fin m) : IsCompact (domain j) := by
    by_cases h : j = i <;> simp only [domain,h,ite_true,ite_false]
    · exact isCompact_Icc.diff hV
    · exact isCompact_Icc
  have closed : IsClosed bad := (isCompact_iUnion (fun j ↦ (compact j).image
    (L.smooth_plane j).continuous)).isClosed.union (L.finite_crossings.image _).isClosed
  have good : L.plane i θ ∉ bad := by
    rintro (h | ⟨p,hp,he⟩)
    · obtain ⟨j,t,ht,he⟩ := mem_iUnion.mp h
      have ht' : t ∈ Icc (0 : ℝ) (2*π) := by
        by_cases h : j = i <;> simp [domain,h] at ht <;> tauto
      rcases ht'.2.eq_or_lt with h | h
      · subst t
        have per : L.plane j (2*π) = L.plane j 0 := (L.periodic_plane j).eq
        have hv := (huniq (j,⟨0,le_rfl,two_pi_pos⟩) (per.symm.trans he)).2
        exact hθ.1.ne hv
      · obtain ⟨hj,htθ⟩ := huniq (j,⟨t,ht'.1,h⟩) he
        change j = i at hj
        change t = θ at htθ
        subst j t
        exact (show θ ∉ V from (by simpa [domain] using ht : θ ∈ Icc 0 (2*π) ∧ θ ∉ V).2) hθV
    · obtain ⟨ha,hta⟩ := huniq p.1 he
      obtain ⟨hb,htb⟩ := huniq p.2 (hp.1.symm.trans he)
      have eq : p.1 = p.2 := Prod.ext (ha.trans hb.symm) (Subtype.ext (hta.trans htb.symm))
      exact (lt_irrefl _ (eq ▸ hp.2))
  have graph : L.curve i θ ∉ P.graph.surface.support := Set.disjoint_left.mp P.disjoint
    (L.range_curve_subset_range_lifted i ⟨θ,rfl⟩)
  obtain ⟨a,ha,hplan⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds good)
  obtain ⟨b,hb,hspace⟩ := Metric.mem_nhds_iff.mp
    (P.graph.surface.isCompact.isClosed.isOpen_compl.mem_nhds graph)
  let r := min a b / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have ra : r < a := by dsimp [r]; linarith [min_le_left a b, lt_min ha hb]
  have rb : r < b := by dsimp [r]; linarith [min_le_right a b, lt_min ha hb]
  refine ⟨r,hr,Set.disjoint_left.mpr (fun _ h ↦ hspace (closedBall_subset_ball rb h)),?_,?_⟩
  · intro q h
    have notBad := hplan (closedBall_subset_ball ra h)
    have off (hd : q.2.val ∈ domain q.1) : False :=
      notBad (Or.inl (mem_iUnion.mpr ⟨q.1,q.2.val,hd,rfl⟩))
    have hj : q.1 = i := by
      by_contra ne
      exact off (by simpa [domain,ne] using Ico_subset_Icc_self q.2.property)
    refine ⟨hj,?_⟩
    by_contra ne
    exact off (by simpa [domain,hj] using And.intro (Ico_subset_Icc_self q.2.property) ne)
  · exact fun p hp h ↦ hplan (closedBall_subset_ball ra h) (Or.inr ⟨p,hp,rfl⟩)

end Turaev94.KirbyCalculus
