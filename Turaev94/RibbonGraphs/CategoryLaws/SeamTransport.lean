/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.CategoryProofs.BandCollars
import Mathlib.Logic.Equiv.Prod

/-!
# Joined components under decorated matchings

A fixed boundary interval determines both its incident band and the base on
that band. The two matchings therefore carry the seam equivalence relation
and the distinction between open and closed joined components.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
  {G G' : ColoredRibbonSurface C r s} {H H' : ColoredRibbonSurface C s t} {I J : AmbientIsotopy}

namespace ColoredMatching

/-- The base bijection on an individual band in a decorated matching. -/
noncomputable def baseEquiv (m : ColoredMatching I G G') (b : Fin G.surface.bands) : Base ≃ Base :=
  (m.band_bases b).choose

/-- Matching a band end at a boundary plane fixes its slot. -/
theorem freeEnd_eq (m : ColoredMatching I G G') (e : Base) (i : Fin (e.slots r.length s.length)) :
    (m.bands (G.surface.freeEnd e i).1, m.baseEquiv (G.surface.freeEnd e i).1 (G.surface.freeEnd e i).2) =
      G'.surface.freeEnd e i := by
  let b := G.surface.freeEnd e i
  let c := G'.surface.freeEnd e i
  let x : Space := ((i.val : ℝ) + 1,0,e.coordinate)
  have hx : x ∈ standardInterval i e.coordinate := ⟨⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩,rfl,rfl⟩
  have h₁ := hx
  rw [← G.surface.base_freeEnd] at h₁
  have h₂ := hx
  rw [← G'.surface.base_freeEnd] at h₂
  have hf : I.endpoint x = x := I.fixed 1 ⟨zero_le_one,le_rfl⟩ x (by cases e <;> simp [x,Base.coordinate])
  have h₃ := mem_image_of_mem I.endpoint h₁
  rw [hf, (m.band_bases b.1).choose_spec.2 b.2] at h₃
  change x ∈ (G'.surface.band (m.bands b.1)).base (m.baseEquiv _ b.2) at h₃
  change x ∈ (G'.surface.band c.1).base c.2 at h₂
  have eq : m.bands b.1 = c.1 := by
    by_contra ne
    exact disjoint_left.mp (G'.surface.disjoint_bands ne)
      ((G'.surface.band _).base_subset_support _ h₃) ((G'.surface.band _).base_subset_support _ h₂)
  apply Prod.ext eq
  rw [eq] at h₃
  exact Rectangle.base_eq_of_mem h₃ h₂

theorem map_seam_equivalence_relation {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ x y, R x y → S (f x) (f y)) {x y : α} (p : Relation.EqvGen R x y) :
    Relation.EqvGen S (f x) (f y) := by
  induction p with
  | rel _ _ p => exact .rel _ _ (h _ _ p)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem map_seam (m : ColoredMatching I G G') (n : ColoredMatching J H H') (b c)
    (h : meetsAtSeam G.surface H.surface b c) :
    meetsAtSeam G'.surface H'.surface ((m.bands.sumCongr n.bands) b) ((m.bands.sumCongr n.bands) c) := by
  obtain ⟨i,rfl,rfl⟩ := h
  exact ⟨i,congrArg Sum.inl (congrArg Prod.fst (m.freeEnd_eq .top i)),
    congrArg Sum.inr (congrArg Prod.fst (n.freeEnd_eq .bottom i))⟩

/-- Match the components of the two seam equivalence relations. -/
noncomputable def joinedBandEquiv (m : ColoredMatching I G G') (n : ColoredMatching J H H') :
    JoinedBand G.surface H.surface ≃ JoinedBand G'.surface H'.surface where
  toFun := Quotient.map _ (fun _ _ ↦ map_seam_equivalence_relation _ (map_seam m n))
  invFun := Quotient.map _ (fun _ _ ↦ map_seam_equivalence_relation _ (map_seam m.symm n.symm))
  left_inv := by
    rintro ⟨b|b⟩ <;> apply congrArg (joinedComponent G.surface H.surface)
    · exact congrArg Sum.inl (m.bands.symm_apply_apply b)
    · exact congrArg Sum.inr (n.bands.symm_apply_apply b)
  right_inv := by
    rintro ⟨b|b⟩ <;> apply congrArg (joinedComponent G'.surface H'.surface)
    · exact congrArg Sum.inl (m.bands.apply_symm_apply b)
    · exact congrArg Sum.inr (n.bands.apply_symm_apply b)

private theorem map_baseJoined (m : ColoredMatching I G G') (n : ColoredMatching J H H')
    (b : StackBand G.surface H.surface) (e : Base) (hb : baseJoined G.surface H.surface b e) :
    baseJoined G'.surface H'.surface ((m.bands.sumCongr n.bands) b)
      (match b with | .inl a => m.baseEquiv a e | .inr a => n.baseEquiv a e) := by
  cases b with
  | inl a =>
    obtain ⟨i,hi⟩ := hb
    have h : G.surface.freeEnd .top i = (a,e) := G.surface.ends.symm_apply_eq.mpr hi.symm
    have he := m.freeEnd_eq .top i
    rw [h] at he
    exact ⟨i, G'.surface.ends.eq_symm_apply.mp he⟩
  | inr a =>
    obtain ⟨i,hi⟩ := hb
    have h : H.surface.freeEnd .bottom i = (a,e) := H.surface.ends.symm_apply_eq.mpr hi.symm
    have he := n.freeEnd_eq .bottom i
    rw [h] at he
    exact ⟨i, H'.surface.ends.eq_symm_apply.mp he⟩

private theorem map_closed (m : ColoredMatching I G G') (n : ColoredMatching J H H')
    {A : JoinedBand G.surface H.surface} (h : A.IsClosed _ _) :
    ((m.joinedBandEquiv n) A).IsClosed _ _ := by
  intro b hb e
  obtain ⟨(a|a),rfl⟩ := (m.bands.sumCongr n.bands).surjective b
  · obtain ⟨d,rfl⟩ := (m.baseEquiv a).surjective e
    exact map_baseJoined m n (.inl a) d (h (.inl a) ((m.joinedBandEquiv n).injective hb) d)
  · obtain ⟨d,rfl⟩ := (n.baseEquiv a).surjective e
    exact map_baseJoined m n (.inr a) d (h (.inr a) ((m.joinedBandEquiv n).injective hb) d)

/-- Closing every band end at the seam is invariant under both decorated matchings. -/
theorem isClosed_joinedBandEquiv_iff (m : ColoredMatching I G G') (n : ColoredMatching J H H')
    (A : JoinedBand G.surface H.surface) : ((m.joinedBandEquiv n) A).IsClosed _ _ ↔ A.IsClosed _ _ := by
  refine ⟨fun h ↦ ?_,map_closed m n⟩
  have p := map_closed m.symm n.symm h
  change ((m.joinedBandEquiv n).symm ((m.joinedBandEquiv n) A)).IsClosed _ _ at p
  rwa [Equiv.symm_apply_apply] at p

end ColoredMatching
end Turaev94.RibbonGraphs

