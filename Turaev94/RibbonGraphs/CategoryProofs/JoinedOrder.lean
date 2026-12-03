/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.JoinedPaths
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Linear or cyclic order of the pieces in a joined band

Order the component by following its directed core. A final-to-initial seam
is present precisely in the closed case. This supplies the finite indexing
for rectangular and annular chart gluing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.JoinedBand

open CategoryTheory Function Relation Equiv
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)
  (A : JoinedBand G.surface H.surface)

private theorem exists_cycle :
    ∃ σ : Perm (A.Pieces G H), σ.IsCycleOn Set.univ ∧
      ∀ x y : A.Pieces G H, StackBand.Step G H x.val y.val → σ x = y := by
  let E := {p : A.Pieces G H × A.Pieces G H // StackBand.Step G H p.1.val p.2.val}
  let src (e : E) := e.val.1
  let dst (e : E) := e.val.2
  have hs : Injective src := by
    intro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩ eq
    change a = c at eq
    subst c
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (StackBand.Step.right_unique G H h k)))
  have ht : Injective dst := by
    intro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩ eq
    change b = d at eq
    subst d
    exact Subtype.ext (Prod.ext (Subtype.ext (StackBand.Step.left_unique G H h k)) rfl)
  obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair src dst hs ht
  have step (x y : A.Pieces G H) (h : StackBand.Step G H x.val y.val) : σ x = y :=
    hσ ⟨(x,y),h⟩
  have reach {b c} (h : ReflTransGen (StackBand.Step G H) b c)
      (hb : joinedComponent G.surface H.surface b = A) :
      ∃ hc : joinedComponent G.surface H.surface c = A, σ.SameCycle ⟨b,hb⟩ ⟨c,hc⟩ := by
    induction h with
    | refl => exact ⟨hb,.rfl⟩
    | @tail p q _ h ih =>
      obtain ⟨hp,hh⟩ := ih
      have hq := (h.joinedComponent_eq G H).symm.trans hp
      exact ⟨hq,step ⟨p,hp⟩ ⟨q,hq⟩ h ▸ hh.apply_right⟩
  refine ⟨σ,⟨by simpa using σ.bijective,fun x _ y _ ↦ ?_⟩,step⟩
  obtain ⟨z,h,k⟩ := StackBand.common_successor G H (x.property.trans y.property.symm)
  obtain ⟨_,hx⟩ := reach h x.property
  obtain ⟨_,hy⟩ := reach k y.property
  exact hx.trans hy.symm

private theorem exists_first : ∃ x : A.Pieces G H, A.IsClosed G.surface H.surface ∨
    ¬ baseJoined G.surface H.surface x.val (StackBand.start G H x.val) := by
  by_cases hc : A.IsClosed G.surface H.surface
  · obtain ⟨b,hb⟩ := Quotient.exists_rep A
    exact ⟨⟨b,hb⟩,Or.inl hc⟩
  · obtain ⟨x,h,_⟩ := A.existsUnique_initial G H hc
    exact ⟨x,Or.inr h⟩

/-- Index every band once along its core. The last band joins the first exactly
when the component closes into an annulus. -/
theorem exists_ordered_pieces :
    ∃ (n : ℕ) (_ : 0 < n) (e : Fin n ≃ A.Pieces G H), ∀ i j : Fin n,
      StackBand.Step G H (e i).val (e j).val ↔
        j.val = i.val + 1 ∨ A.IsClosed G.surface H.surface ∧ i.val + 1 = n ∧ j.val = 0 := by
  classical
  let : Fintype (A.Pieces G H) := Fintype.ofFinite _
  obtain ⟨σ,hσ,follow⟩ := exists_cycle G H A
  obtain ⟨x,hx⟩ := exists_first G H A
  let U := (Finset.univ : Finset (A.Pieces G H))
  have cyc : σ.IsCycleOn (U : Set (A.Pieces G H)) := by simpa [U] using hσ
  have mx : x ∈ U := Finset.mem_univ x
  let n := U.card
  have hn : 0 < n := Finset.card_pos.mpr ⟨x,mx⟩
  let pos (i : Fin n) := (σ ^ i.val) x
  have bij : Bijective pos := by
    refine ⟨fun i j h ↦ Fin.ext (cyc.injOn_pow_apply mx i.isLt j.isLt h),fun y ↦ ?_⟩
    obtain ⟨i,hi,h⟩ := cyc.exists_pow_eq mx (Finset.mem_univ y)
    exact ⟨⟨i,hi⟩,h⟩
  let e := Equiv.ofBijective pos bij
  have e₀ : e ⟨0,hn⟩ = x := rfl
  have reaches (i : Fin n) : σ (e i) = (σ ^ (i.val+1)) x := by
    change σ ((σ ^ i.val) x) = _
    rw [pow_succ',Perm.mul_apply]
  have last_eq (i : Fin n) (hi : i.val+1 = n) : σ (e i) = x := by
    rw [reaches,hi]
    exact cyc.pow_card_apply mx
  have isStep (b c : A.Pieces G H) (he : σ b = c)
      (joined : baseJoined G.surface H.surface c.val (StackBand.start G H c.val)) :
      StackBand.Step G H b.val c.val := by
    obtain ⟨d,hd⟩ := (StackBand.baseJoined_start_iff G H c.val).mp joined
    let d' : A.Pieces G H := ⟨d,(hd.joinedComponent_eq G H).trans c.property⟩
    have eq := σ.injective (he.trans (follow d' c hd).symm)
    exact eq ▸ hd
  refine ⟨n,hn,e,fun i j ↦ ⟨fun step ↦ ?_,fun order ↦ ?_⟩⟩
  · have he := follow (e i) (e j) step
    by_cases h : i.val+1 < n
    · have eq : e j = e ⟨i.val+1,h⟩ := he.symm.trans (reaches i)
      exact Or.inl (congrArg Fin.val (e.injective eq))
    · have hlast : i.val+1 = n := by omega
      have eq := he.symm.trans (last_eq i hlast)
      have j₀ := e.injective (eq.trans e₀.symm)
      refine Or.inr ⟨?_,hlast,congrArg Fin.val j₀⟩
      obtain hc|hx := hx
      · exact hc
      · exact (hx ((StackBand.baseJoined_start_iff G H _).mpr ⟨_,eq ▸ step⟩)).elim
  · obtain hj|⟨hc,hi,hj⟩ := order
    · have he : σ (e i) = e j := by rw [reaches,← hj]; rfl
      apply isStep _ _ he
      by_contra missing
      obtain hc|hx := hx
      · exact missing (hc _ (e j).property _)
      · have hnc : ¬ A.IsClosed G.surface H.surface := fun hc ↦ hx (hc _ x.property _)
        have eq := (A.existsUnique_initial G H hnc).unique missing hx
        have j₀ := congrArg Fin.val (e.injective (eq.trans e₀.symm))
        change j.val = 0 at j₀
        omega
    · have j₀ : j = ⟨0,hn⟩ := Fin.ext hj
      apply isStep _ _ _ (hc _ (e j).property _)
      rw [j₀,e₀,last_eq i hi]

end Turaev94.RibbonGraphs.JoinedBand
