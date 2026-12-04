/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
public import Turaev94.RibbonGraphs.Projection

/-!
# Compact supports for ambient width changes

The active portion of a band lies away from both bases. Its compact image
therefore misses all coupons and both boundary planes. An entire annulus can
be active. Each resulting plateau avoids every other strand and every coupon.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function
open scoped Topology ContDiff

variable {k l : ℕ} (G : RibbonSurface k l)

/-- The smooth chart of a core-carrying piece. -/
def strandPatch : G.Strand → SmoothPatch
  | .inl b => (G.band b).toSmoothPatch
  | .inr a => (G.annulus a).toSmoothPatch

private theorem strandPatch_disjoint : Pairwise fun i j ↦
    Disjoint (G.strandPatch i).support (G.strandPatch j).support := by
  rintro (b|a) (c|d) ne
  · exact G.disjoint_bands (fun h ↦ ne (congrArg Sum.inl h))
  · exact G.band_annulus b d
  · exact (G.band_annulus c a).symm
  · exact G.disjoint_annuli (fun h ↦ ne (congrArg Sum.inr h))

private theorem active_band_avoids {b : Fin G.bands} {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    (ne : ∀ e : Base, p.2 ≠ e.coordinate) :
    ((G.band b).param p).2.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ q, (G.band b).param p ∉ (G.coupon q).support := by
  let x := (G.band b).param p
  have mem : x ∈ (G.band b).support := ⟨p,hp,rfl⟩
  have out (e : Base) : x ∉ (G.band b).base e := by
    rintro ⟨u,hu,he⟩
    have hu' : (u,e.coordinate) ∈ unitSquare := ⟨hu,by cases e <;> norm_num [Base.coordinate]⟩
    exact ne e (congrArg Prod.snd ((G.band b).embedding hu' hp he)).symm
  have hs : x ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b,mem⟩))
  have hz : ¬(x.2.2 = 0 ∨ x.2.2 = 1) := by
    intro h
    obtain ⟨c,e,hc,_⟩ := G.exists_free_base hs h
    by_cases eq : c = b
    · exact out e (eq ▸ hc)
    · exact disjoint_left.mp (G.disjoint_bands eq) ((G.band c).base_subset_support e hc) mem
  refine ⟨⟨(G.in_slab x hs).1.lt_of_ne (fun h ↦ hz (.inl h.symm)),
    (G.in_slab x hs).2.lt_of_ne (fun h ↦ hz (.inr h))⟩,?_⟩
  intro q hq
  obtain ⟨e,_,_,_,he⟩ := (G.band_coupon b q x).mp ⟨mem,hq⟩
  exact out e he

/-- Simultaneous compact plateaus for all width changes, equal to one on
the active chart parameters and disjoint from the other pieces. -/
theorem exists_width_plateaus (r : Fin G.bands → ℝ → ℝ)
    (ends : ∀ b (e : Base), r b =ᶠ[𝓝 e.coordinate] fun _ ↦ 1) :
    ∃ β : G.Strand → Space → ℝ, (∀ i, ContDiff ℝ ∞ (β i)) ∧
      (∀ i, HasCompactSupport (β i)) ∧ (∀ i x, x ∈ tsupport (β i) →
        x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ q, x ∉ (G.coupon q).support) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport (β i)) (G.strandPatch j).support) ∧
      (∀ b p, p ∈ unitSquare → r b p.2 ≠ 1 → β (.inl b) ((G.band b).param p) = 1) ∧
      ∀ j p, p ∈ unitSquare → β (.inr j) ((G.annulus j).param p) = 1 := by
  classical
  let E b := closure {t | r b t ≠ 1}
  let active : G.Strand → Set Space := fun i ↦ match i with
    | .inl b => (G.band b).param '' (unitSquare ∩ Prod.snd ⁻¹' E b)
    | .inr j => (G.annulus j).support
  have compact (i) : IsCompact (active i) := by
    cases i with
    | inl b => exact ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_closure.preimage continuous_snd)).image (G.band b).smooth.continuous
    | inr j => exact (G.annulus j).isCompact_support
  let U (i : G.Strand) : Set Space := ((fun x : Space ↦ x.2.2) ⁻¹' Ioo 0 1) ∩
    (⋂ q, (G.coupon q).supportᶜ) ∩ ⋂ j : {j : G.Strand // j ≠ i}, (G.strandPatch j.val).supportᶜ
  have op i : IsOpen (U i) := ((isOpen_Ioo.preimage continuous_snd.snd).inter
    (isOpen_iInter_of_finite fun q ↦ (G.coupon q).isCompact_support.isClosed.isOpen_compl)).inter
      (isOpen_iInter_of_finite fun j ↦ (G.strandPatch j.val).isCompact_support.isClosed.isOpen_compl)
  have sub (i) : active i ⊆ U i := by
    intro x hx
    have onP : x ∈ (G.strandPatch i).support := by
      cases i with
      | inl b => obtain ⟨p,hp,rfl⟩ := hx; exact ⟨p,hp.1,rfl⟩
      | inr j => exact hx
    refine ⟨?_,mem_iInter.mpr fun j hj ↦ disjoint_left.mp (G.strandPatch_disjoint j.property) hj onP⟩
    suffices H : x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ q, x ∉ (G.coupon q).support from
      ⟨H.1,mem_iInter.mpr H.2⟩
    cases i with
    | inl b =>
      obtain ⟨p,⟨hp,he⟩,rfl⟩ := hx
      apply G.active_band_avoids hp
      intro e eq
      apply (mem_closure_iff_frequently.mp he)
      exact eq.symm ▸ (ends b e).mono (fun t ht hh ↦ hh ht)
    | inr j => exact ⟨G.annulus_interior j hx,fun q hq ↦ disjoint_left.mp (G.coupon_annulus q j) hq hx⟩
  choose β sm cp inc one using fun i ↦ exists_smooth_plateau (compact i) (op i) (sub i)
  exact ⟨β,sm,cp,fun i x hx ↦ ⟨(inc i hx).1.1,mem_iInter.mp (inc i hx).1.2⟩,
    fun i j ne ↦ disjoint_left.mpr fun x hx ↦ mem_iInter.mp (inc i hx).2 ⟨j,ne.symm⟩,
    fun b p hp hn ↦ (one (.inl b) _ ⟨p,⟨hp,subset_closure hn⟩,rfl⟩).self_of_nhds,
    fun j p hp ↦ (one (.inr j) _ ⟨p,hp,rfl⟩).self_of_nhds⟩

end Turaev94.RibbonGraphs.RibbonSurface
