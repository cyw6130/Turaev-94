/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation

/-!
# The retained graph in an isotopic representative

An endpoint matching permutes the annuli of the entire graph. Restricting
the target to the images of the old annuli recovers the retained colored
graph, including every coupon, band, port, and morphism. The complementary
indices keep the original labels of the surgery components.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.AdjoinedAnnuli

open CategoryTheory RibbonGraphs Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private def retainedPieces (G : RibbonSurface 0 0) {n : ℕ} (a : Fin n ↪ Fin G.annuli) :
    RibbonPieces :=
  { G.toRibbonPieces with annuli := n, annulus := G.annulus ∘ a }

private theorem retained_subset (G : RibbonSurface 0 0) {n : ℕ} (a : Fin n ↪ Fin G.annuli) :
    (retainedPieces G a).support ⊆ G.support := by
  rintro x ((hb | ha) | hq)
  · exact Or.inl (Or.inl hb)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a i,hi⟩))
  · exact Or.inr hq

private def retainedSurface (G : RibbonSurface 0 0) {n : ℕ} (a : Fin n ↪ Fin G.annuli) :
    RibbonSurface 0 0 where
  toRibbonPieces := retainedPieces G a
  arity := G.arity
  ends := G.ends
  interval := G.interval
  ordered := G.ordered
  base_eq := G.base_eq
  disjoint_bands := G.disjoint_bands
  disjoint_annuli _ _ hij := G.disjoint_annuli (a.injective.ne hij)
  disjoint_coupons := G.disjoint_coupons
  band_annulus b i := G.band_annulus b (a i)
  coupon_annulus q i := G.coupon_annulus q (a i)
  band_coupon := G.band_coupon
  in_slab p hp := G.in_slab p (retained_subset G a hp)
  smooth_seams p hp := by
    obtain ⟨U,f,hU,hpU,hf,hd,h⟩ := G.smooth_seams p (retained_subset G a hp)
    exact ⟨U,f,hU,hpU,hf,hd,fun x hx ↦ h x ⟨hx.1,retained_subset G a hx.2⟩⟩
  orientation := by
    obtain ⟨v,hv,hb,ha,hq,he⟩ := G.orientation
    exact ⟨v,hv.mono (retained_subset G a),hb,fun i ↦ ha (a i),hq,
      fun p hp ↦ he p (retained_subset G a hp)⟩
  collars := by
    obtain ⟨δ,hδ,hδ',h₀,h₁⟩ := G.collars
    have collar (p : Space) (h : p ∈ G.support ↔ ∃ i : Fin 0, p ∈ standardInterval i p.2.2) :
        p ∈ (retainedPieces G a).support ↔ ∃ i : Fin 0, p ∈ standardInterval i p.2.2 :=
      ⟨fun hp ↦ h.mp (retained_subset G a hp), fun ⟨i,_⟩ ↦ i.elim0⟩
    exact ⟨δ,hδ,hδ',fun p hz ↦ collar p (h₀ p hz),fun p hz ↦ collar p (h₁ p hz)⟩

private def retainedGraph (G : ColoredRibbonSurface C [] []) {n : ℕ} (a : Fin n ↪ Fin G.surface.annuli) :
    ColoredRibbonSurface C [] [] where
  surface := retainedSurface G.surface a
  bandColor := G.bandColor
  annulusColor := G.annulusColor ∘ a
  input_colors := G.input_colors
  output_colors := G.output_colors
  couponColor := G.couponColor

variable {old whole H : ColoredRibbonSurface C [] []} {m : ℕ}
    (pieces : AdjoinedAnnuli old whole m) {I : AmbientIsotopy} (h : ColoredMatching I whole H)

/-- After transporting the entire surface, keep all bands, coupons, and precisely
the annuli originally belonging to the old graph. -/
private def retained : ColoredRibbonSurface C [] [] :=
  retainedGraph H (Function.Embedding.inl.trans (pieces.annuli.trans h.annuli).toEmbedding)

/-- The transported complementary annuli have exactly the original surgery labels. -/
private def transportedPieces : AdjoinedAnnuli (pieces.retained h) H m where
  bands := Equiv.refl _
  coupons := Equiv.refl _
  annuli := pieces.annuli.trans h.annuli
  band_eq _ := rfl
  band_color _ := rfl
  coupon_eq _ := rfl
  coupon_ports _ _ := rfl
  coupon_boundary _ e := by cases e <;> rfl
  coupon_color _ := HEq.rfl
  annulus_eq _ := rfl
  annulus_color _ := rfl

/-- The same ambient isotopy matches the old graph to the retained graph. -/
private def retainedMatching : ColoredMatching I old (pieces.retained h) where
  bands := pieces.bands.trans h.bands
  annuli := Equiv.refl _
  coupons := pieces.coupons.trans h.coupons
  band_surface b := by rw [pieces.band_eq b]; exact h.band_surface _
  band_bases b := by rw [pieces.band_eq b]; exact h.band_bases _
  band_color b := (pieces.band_color b).trans (h.band_color _)
  annulus_surface a := by rw [pieces.annulus_eq a]; exact h.annulus_surface _
  annulus_direction a := by rw [pieces.annulus_eq a]; exact h.annulus_direction _
  annulus_color a := (pieces.annulus_color a).trans (h.annulus_color _)
  coupon_surface q := by rw [pieces.coupon_eq q]; exact h.coupon_surface _
  coupon_bases q e := by rw [pieces.coupon_eq q]; exact h.coupon_bases _ e
  coupon_attachments q e := by rw [pieces.coupon_ports q e]; exact h.coupon_attachments _ e
  coupon_boundary q e := ((pieces.coupon_boundary q e).trans (h.coupon_boundary _ e)).trans
    ((pieces.transportedPieces h).coupon_boundary _ e).symm
  coupon_color q := (pieces.coupon_color q).trans (h.coupon_color _)

/-- A generic sliced representative of the union carries an ambient matching of
the old graph and a numbered complement. On each new annulus the matching
transports its oriented surface, its directed boundary, and its color. -/
theorem exists_sliced_representative
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (d : D.SlicedProjection)
      (I : AmbientIsotopy) (R : ColoredRibbonSurface C [] []) (parts : AdjoinedAnnuli R H m),
      d.realization = whole.isotopyClass ∧ Nonempty (ColoredMatching I old R) ∧
      ∀ i : Fin m, let a := pieces.annuli (.inr i); let b := parts.annuli (.inr i)
        I.tangentEndpoint '' (whole.surface.annulus a).orientedSupport =
          (H.surface.annulus b).orientedSupport ∧
        I.endpoint '' (whole.surface.annulus a).directedBoundary =
          (H.surface.annulus b).directedBoundary ∧ whole.annulusColor a = H.annulusColor b := by
  obtain ⟨H,D,d,hd⟩ := generic whole
  obtain ⟨I,⟨h⟩⟩ := (whole.isotopyClass_eq_iff H).mp hd.symm
  exact ⟨H,D,d,I,pieces.retained h,pieces.transportedPieces h,hd,⟨pieces.retainedMatching h⟩,
    fun i ↦ ⟨h.annulus_surface (pieces.annuli (.inr i)),h.annulus_direction _,h.annulus_color _⟩⟩

end Turaev94.KirbyCalculus.AdjoinedAnnuli
