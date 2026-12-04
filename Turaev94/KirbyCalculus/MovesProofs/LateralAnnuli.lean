/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnularGraph
public import Turaev94.KirbyCalculus.ColoredPresentation
public import Turaev94.RibbonGraphs.CategoryLaws.ShearMatching

/-!
# Retaining the old graph after adjoining a lateral annulus

The new circle is component zero. The old component labels are shifted by
successor, independently of the piece numbering in the juxtaposition.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.AdjoinedAnnuli

open CategoryTheory RibbonGraphs Set
open scoped ContDiff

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

private def insertLabel {a m : ℕ} : Fin a ⊕ Fin (m+1) ≃ Fin 1 ⊕ (Fin a ⊕ Fin m) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Fin.cases (.inl 0) (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (fun _ ↦ .inr 0) (Sum.elim Sum.inl (Sum.inr ∘ Fin.succ))
  left_inv := by
    rintro (i|i)
    · rfl
    · cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (i|i|i)
    · exact congrArg Sum.inl (Subsingleton.elim 0 i)
    · rfl
    · rfl

private noncomputable def matchingOfInclusion {G H : ColoredRibbonSurface C [] []}
    {b : Fin G.surface.bands ≃ Fin H.surface.bands}
    {n : Fin G.surface.annuli ≃ Fin H.surface.annuli}
    {q : Fin G.surface.coupons ≃ Fin H.surface.coupons}
    {a : ℝ → ℝ} (h : LateralInclusion G H a b n q) (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 = 0) (h₁ : a 1 = 0) :
    ColoredMatching (AmbientIsotopy.ofLateralShift ha h₀ h₁) G H := by
  let I := AmbientIsotopy.ofLateralShift ha h₀ h₁
  have he : I.endpoint = lateralShift a := AmbientIsotopy.endpoint_ofLateralShift ha h₀ h₁
  have ht : I.tangentEndpoint = lateralTangent a := by
    funext x
    simp only [AmbientIsotopy.tangentEndpoint, he, lateralShift_fderiv ha, lateralTangent]
  have oriented (P Q : SmoothPatch) (hQ : EqOn Q.param (lateralShift a ∘ P.param) unitSquare) :
      I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport := by
    rw [ht, ← P.shear_orientedSupport ha]
    exact SmoothPatch.orientedSupport_eq_of_eqOn hQ.symm
  have base (P Q : SmoothPatch) (hQ : EqOn Q.param (lateralShift a ∘ P.param) unitSquare) (d : Base) :
      I.endpoint '' P.base d = Q.base d := by
    rw [he, ← P.shear_base ha d]
    exact SmoothPatch.base_eq_of_eqOn hQ.symm d
  refine {
    bands := b, annuli := n, coupons := q
    band_surface := fun i ↦ oriented _ _ (fun _ ↦ h.band i _)
    band_bases := fun i ↦ ⟨Equiv.refl _, (h.start i).symm, base _ _ (fun _ ↦ h.band i _)⟩
    band_color := fun i ↦ (h.band_color i).symm
    annulus_surface := fun i ↦ oriented _ _ (fun _ ↦ h.annulus i _)
    annulus_direction := fun i ↦ ?_
    annulus_color := fun i ↦ (h.annulus_color i).symm
    coupon_surface := fun i ↦ oriented _ _ (fun _ ↦ h.coupon i _)
    coupon_bases := fun i ↦ base _ _ (fun _ ↦ h.coupon i _)
    coupon_attachments := fun i e ↦ he ▸ h.attachments i e
    coupon_boundary := h.boundary
    coupon_color := h.color }
  unfold Annulus.directedBoundary
  rw [h.direction]
  exact base _ _ (fun _ ↦ h.annulus i _) _


/-- Split the actual charts of the juxtaposition into those of the old graph
and the enlarged family of surgery annuli. -/
theorem exists_of_singleGraph_juxtaposition
    {old whole K : ColoredRibbonSurface C [] []} {m : ℕ} (parts : AdjoinedAnnuli old whole m)
    (A : Annulus) (bb : A.IsBlackboard) (inside : ∀ x ∈ A.support, x.2.2 ∈ Ioo (0 : ℝ) 1) (X : C)
    (T : Juxtaposition (A.singleGraph bb inside X) whole K)
    (h₀ : T.placement.rightShift 0 = 0) (h₁ : T.placement.rightShift 1 = 0) :
    ∃ (R : ColoredRibbonSurface C [] []) (next : AdjoinedAnnuli R K (m+1)),
      Nonempty (ColoredMatching (AmbientIsotopy.ofLateralShift T.placement.right_smooth h₀ h₁) old R) ∧
      next.annuli (.inr 0) = T.annuli (.inl (0 : Fin 1)) ∧
      ∀ i, next.annuli (.inr i.succ) = T.annuli (.inr (parts.annuli (.inr i))) := by
  let keep : Fin old.surface.annuli ↪ Fin K.surface.annuli :=
    Function.Embedding.inl.trans (parts.annuli.toEmbedding.trans (Function.Embedding.inr.trans T.annuli.toEmbedding))
  let R := retainedGraph K keep
  let allLabels := insertLabel.trans ((Equiv.sumCongr (Equiv.refl (Fin 1)) parts.annuli).trans T.annuli)
  let next : AdjoinedAnnuli R K (m+1) := {
    bands := Equiv.refl _, coupons := Equiv.refl _, annuli := allLabels
    band_eq _ := rfl, band_color _ := rfl, coupon_eq _ := rfl, coupon_ports _ _ := rfl
    coupon_boundary q e := by cases e <;> rfl
    coupon_color _ := HEq.rfl, annulus_eq _ := rfl, annulus_color _ := rfl }
  let bands : Fin old.surface.bands ≃ Fin R.surface.bands :=
    parts.bands.trans ((Equiv.emptySum (Fin 0) _).symm.trans T.bands)
  let coupons : Fin old.surface.coupons ≃ Fin R.surface.coupons :=
    parts.coupons.trans ((Equiv.emptySum (Fin 0) _).symm.trans T.coupons)
  have incl : LateralInclusion old R T.placement.rightShift bands (Equiv.refl _) coupons := {
    band := fun i p hp ↦ (T.right.band (parts.bands i) p hp).trans (by rw [parts.band_eq i])
    start := fun i ↦ (T.right.start (parts.bands i)).trans (by rw [parts.band_eq i])
    band_color := fun i ↦ (T.right.band_color (parts.bands i)).trans (parts.band_color i).symm
    annulus := fun i p hp ↦ (T.right.annulus (parts.annuli (.inl i)) p hp).trans (by rw [parts.annulus_eq i])
    direction := fun i ↦ (T.right.direction (parts.annuli (.inl i))).trans (by rw [parts.annulus_eq i])
    annulus_color := fun i ↦ (T.right.annulus_color (parts.annuli (.inl i))).trans (parts.annulus_color i).symm
    coupon := fun i p hp ↦ (T.right.coupon (parts.coupons i) p hp).trans (by rw [parts.coupon_eq i])
    attachments := fun i e ↦ by
      rw [parts.coupon_ports i e]
      exact T.right.attachments _ _
    boundary := fun i e ↦ (parts.coupon_boundary i e).trans ((T.right.boundary _ e).trans
      (next.coupon_boundary (coupons i) e).symm)
    color := fun i ↦ (parts.coupon_color i).trans (T.right.color _) }
  exact ⟨R,next,⟨matchingOfInclusion incl T.placement.right_smooth h₀ h₁⟩,rfl,fun _ ↦ rfl⟩

end Turaev94.KirbyCalculus.AdjoinedAnnuli
