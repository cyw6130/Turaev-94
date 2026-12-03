/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.MarkedCollars
public import Turaev94.RibbonGraphs.CategoryLaws.CouponTransport
import Turaev94.RibbonGraphs.CategoryLaws.LocalizedIsotopy
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Reparametrizing height inside a top collar

A motion that preserves both horizontal coordinates and is stationary
below the top collar preserves the oriented ribbons, their distinguished
sides and every coupon marking. Its inverse has the same properties.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology

/-- The endpoint is horizontal-coordinate preserving and supported in the indicated top collar. -/
structure AmbientIsotopy.ChangesTopCollar (I : AmbientIsotopy) (d : ℝ) : Prop where
  horizontal : ∀ p ∈ slab, (I.endpoint p).1 = p.1 ∧ (I.endpoint p).2.1 = p.2.1
  fixed : ∀ p ∈ slab, p.2.2 < 1-d → I.endpoint p = p

theorem AmbientIsotopy.ChangesTopCollar.symm {I : AmbientIsotopy} {d : ℝ} (h : I.ChangesTopCollar d) :
    I.symm.ChangesTopCollar d := by
  constructor
  · intro p hp
    have he := h.horizontal (I.symm.endpoint p) (I.inv_maps_slab 1 ⟨zero_le_one,le_rfl⟩ hp)
    rw [show I.endpoint (I.symm.endpoint p) = p from I.symm.leftInvOn_endpoint hp] at he
    exact ⟨he.1.symm,he.2.symm⟩
  · intro p hp hz
    have inv := I.leftInvOn_endpoint hp
    rwa [h.fixed p hp hz] at inv

private theorem fixed_tangent {I : AmbientIsotopy} {d : ℝ} (h : I.ChangesTopCollar d)
    {p : Space} (hp : p ∈ slab) (hz : p.2.2 < 1-d) (v : Space) : I.tangentEndpoint (p,v) = (p,v) := by
  have N : ∀ᶠ x : Space in 𝓝 p, x.2.2 < 1-d := (isOpen_lt continuous_snd.snd continuous_const).mem_nhds hz
  refine (AmbientIsotopy.tangentEndpoint_eq_of_eventuallyEq (I := I) (J := AmbientIsotopy.refl) hp ?_ v).trans ?_
  rotate_left
  · rw [AmbientIsotopy.tangentEndpoint_refl]; rfl
  filter_upwards [N.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx xs
  exact h.fixed x xs hx

private theorem transverse {I : AmbientIsotopy} {d : ℝ} (h : I.ChangesTopCollar d)
    {p : Space} (hp : p ∈ slab) (v : Space) : (I.tangentEndpoint (p,v)).2.2.1 = v.2.1 := by
  have unique : UniqueDiffOn ℝ slab := by
    have he : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc (0:ℝ) 1) := by
      ext x; simp only [slab,mem_prod,mem_univ,true_and,mem_ofPred_eq]
    rw [he]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
  have eq : EqOn (transverseCoord ∘ I.endpoint) transverseCoord slab := fun _ hx ↦ (h.horizontal _ hx).2
  have hd := fderivWithin_congr' (𝕜 := ℝ) eq hp
  rw [fderivWithin_eq_fderiv (unique _ hp) ((transverseCoord.differentiable.comp I.differentiable_endpoint) _),
    fderivWithin_eq_fderiv (unique _ hp) (transverseCoord.differentiable _),
    fderiv_comp _ (transverseCoord.differentiable _) (I.differentiable_endpoint _),transverseCoord.fderiv,transverseCoord.fderiv] at hd
  exact DFunLike.congr_fun hd v

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)}

/-- The aggregate decorations are unchanged by any height reparametrization confined to a short top collar. -/
theorem ColoredRibbonSurface.exists_collar_preserving_ribbon_families (G : ColoredRibbonSurface C r s) :
    ∃ d > 0, ∀ I : AmbientIsotopy, I.ChangesTopCollar d →
      (∀ V, I.tangentEndpoint '' G.orientedRibbons V = G.orientedRibbons V) ∧
      I.endpoint '' G.surface.ribbonSides = G.surface.ribbonSides ∧
      ∀ i, CouponTransport G G i i I.endpoint I.tangentEndpoint := by
  obtain ⟨d,hd,_,co,cs,cq⟩ := G.exists_marked_top_collar
  have oriented {W : C} {p : Space × Space} (h : p ∈ G.orientedRibbons W) : p.1 ∈ slab := by
    obtain ⟨i,_,hi⟩ := h
    exact G.surface.in_slab _ (G.surface.ribbonPatch_subset _ ((G.surface.ribbonPatch i).fst_mem_of_mem_orientedSupport hi))
  have selected {p : Space} (h : p ∈ G.surface.ribbonSides) : p ∈ slab := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact G.surface.in_slab _ (G.surface.ribbonPatch_subset _ (G.surface.ribbonSide_subset _ hi))
  have stays (I : AmbientIsotopy) (h : I.ChangesTopCollar d) {p : Space} (hp : p ∈ slab) (hz : 1-d ≤ p.2.2) :
      1-d ≤ (I.endpoint p).2.2 := by
    by_contra! below
    have eq := h.symm.fixed _ (I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ hp) below
    change I.symm.endpoint (I.endpoint p) = I.endpoint p at eq
    rw [I.leftInvOn_endpoint hp] at eq
    rw [← eq] at below
    linarith
  have move (I : AmbientIsotopy) (h : I.ChangesTopCollar d) :
      (∀ V, MapsTo I.tangentEndpoint (G.orientedRibbons V) (G.orientedRibbons V)) ∧
      MapsTo I.endpoint G.surface.ribbonSides G.surface.ribbonSides := by
    constructor
    · intro V x hx
      obtain ⟨p,v⟩ := x
      have hslab := oriented hx
      by_cases far : p.2.2 < 1-d
      · rwa [fixed_tangent h hslab far]
      · have near := le_of_not_gt far
        have hor := h.horizontal _ hslab
        exact (co V _ _ _ _ hslab (I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ hslab) near (stays I h hslab near)
          hor.1.symm hor.2.symm (transverse h hslab v).symm).mp hx
    · intro p hp
      have hslab := selected hp
      by_cases far : p.2.2 < 1-d
      · rwa [h.fixed p hslab far]
      by_cases bd : p.2.2 = 0 ∨ p.2.2 = 1
      · change I.forward (1,p) ∈ _
        rwa [I.fixed 1 ⟨zero_le_one,le_rfl⟩ p bd]
      have inside : p.2.2 ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hslab.1 (fun he ↦ bd (.inl he.symm)),
        lt_of_le_of_ne hslab.2 (fun he ↦ bd (.inr he))⟩
      have dest := I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ hslab
      have no : ¬((I.endpoint p).2.2 = 0 ∨ (I.endpoint p).2.2 = 1) := by
        intro hy
        have eq := (I.symm.fixed 1 ⟨zero_le_one,le_rfl⟩ _ hy).symm.trans (I.leftInvOn_endpoint hslab)
        exact bd (eq ▸ hy)
      have near := le_of_not_gt far
      have hor := h.horizontal _ hslab
      exact (cs _ _ inside ⟨lt_of_le_of_ne dest.1 (fun h ↦ no (.inl h.symm)),lt_of_le_of_ne dest.2 (fun h ↦ no (.inr h))⟩
        near (stays I h hslab near) hor.1.symm hor.2.symm).mp hp
  refine ⟨d,hd,fun I h ↦ ⟨fun V ↦ ?_,?_,fun i ↦ ?_⟩⟩
  · exact (move I h).1 V |>.image_subset.antisymm (fun x hx ↦ ⟨I.symm.tangentEndpoint x,
      (move I.symm h.symm).1 V hx,I.symm.leftInvOn_tangentEndpoint (oriented hx)⟩)
  · exact (move I h).2.image_subset.antisymm (fun x hx ↦ ⟨I.symm.endpoint x,
      (move I.symm h.symm).2 hx,I.symm.leftInvOn_endpoint (selected hx)⟩)
  · have fixed {S : Set Space} (hs : S ⊆ (G.surface.coupon i).support) : I.endpoint '' S = S :=
      (image_congr (fun x hx ↦ h.fixed x (G.surface.in_slab _ (G.surface.coupon_subset _ (hs hx))) (cq i _ (hs hx)))).trans (image_id' _)
    refine ⟨?_, fun e ↦ fixed ((G.surface.coupon i).base_subset_support e),fun e ↦ ?_,fun _ ↦ rfl,HEq.rfl⟩
    · apply (image_congr (g := id) _).trans (image_id' _)
      rintro ⟨x,v⟩ hx
      have hs := (G.surface.coupon i).fst_mem_of_mem_orientedSupport hx
      exact fixed_tangent h (G.surface.in_slab _ (G.surface.coupon_subset _ hs)) (cq i _ hs) v
    · conv_rhs => rw [← List.map_id (G.surface.attachmentImages i e)]
      apply List.map_congr_left
      intro S hS
      apply fixed
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hS
      rintro _ ⟨z,hz,rfl⟩
      exact (G.surface.coupon i).base_subset_support e ⟨z,⟨(G.surface.interval i e a).left_pos.le.trans hz.1,
        hz.2.trans (G.surface.interval i e a).right_lt_one.le⟩,rfl⟩

end Turaev94.RibbonGraphs

