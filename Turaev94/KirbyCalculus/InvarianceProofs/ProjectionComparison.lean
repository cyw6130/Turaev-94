/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionNeighborhoods
public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionValue
import Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport
import Turaev94.KirbyCalculus.InvarianceProofs.ReplacementMatching
import Turaev94.KirbyCalculus.InvarianceProofs.SlabLocalization
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Independence of the colored surgery projection

The common absolute framings give a simultaneous motion of the full surgery
ribbons. The retained bands, annuli, ordered ports and coupon morphisms match
under that same motion. Closed completeness therefore identifies the scalars
of any two projections, term by term in the Kirby sum.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection TauCeti Set Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private theorem extendMatching {G H V W : ColoredRibbonSurface C [] []} {m : ℕ} {I : AmbientIsotopy}
    (a : AdjoinedAnnuli G V m) (b : AdjoinedAnnuli H W m) (M : ColoredMatching I G H)
    (surgery : ∀ i, let x := a.annuli (.inr i); let y := b.annuli (.inr i)
      I.tangentEndpoint '' (V.surface.annulus x).orientedSupport = (W.surface.annulus y).orientedSupport ∧
      I.endpoint '' (V.surface.annulus x).directedBoundary = (W.surface.annulus y).directedBoundary ∧
      V.annulusColor x = W.annulusColor y) : Nonempty (ColoredMatching I V W) := by
  let B := a.bands.symm.trans (M.bands.trans b.bands)
  let Q := a.coupons.symm.trans (M.coupons.trans b.coupons)
  let A := a.annuli.symm.trans ((M.annuli.sumCongr (Equiv.refl (Fin m))).trans b.annuli)
  have bb (i) : B (a.bands i) = b.bands (M.bands i) := by simp [B]
  have qq (i) : Q (a.coupons i) = b.coupons (M.coupons i) := by simp [Q]
  have ann (j) : I.tangentEndpoint '' (V.surface.annulus j).orientedSupport = (W.surface.annulus (A j)).orientedSupport ∧
      I.endpoint '' (V.surface.annulus j).directedBoundary = (W.surface.annulus (A j)).directedBoundary ∧
      V.annulusColor j = W.annulusColor (A j) := by
    obtain ⟨i,rfl⟩ := a.annuli.surjective j
    cases i with
    | inl i =>
      simp only [A,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,
        ← a.annulus_eq,← b.annulus_eq,← a.annulus_color,← b.annulus_color]
      exact ⟨M.annulus_surface i,M.annulus_direction i,M.annulus_color i⟩
    | inr i => simpa [A] using surgery i
  refine ⟨{ bands := B,coupons := Q,annuli := A
            band_surface := ?_,band_bases := ?_,band_color := ?_
            annulus_surface := fun j ↦ (ann j).1,annulus_direction := fun j ↦ (ann j).2.1
            annulus_color := fun j ↦ (ann j).2.2,coupon_surface := ?_,coupon_bases := ?_
            coupon_attachments := ?_,coupon_boundary := ?_,coupon_color := ?_ }⟩
  · intro j; obtain ⟨i,rfl⟩ := a.bands.surjective j
    rw [bb,← a.band_eq,← b.band_eq]; exact M.band_surface i
  · intro j; obtain ⟨i,rfl⟩ := a.bands.surjective j
    rw [bb,← a.band_eq,← b.band_eq]; exact M.band_bases i
  · intro j; obtain ⟨i,rfl⟩ := a.bands.surjective j
    rw [bb,← a.band_color,← b.band_color]; exact M.band_color i
  · intro j; obtain ⟨i,rfl⟩ := a.coupons.surjective j
    rw [qq,← a.coupon_eq,← b.coupon_eq]; exact M.coupon_surface i
  · intro j e; obtain ⟨i,rfl⟩ := a.coupons.surjective j
    rw [qq,← a.coupon_eq,← b.coupon_eq]; exact M.coupon_bases i e
  · intro j e; obtain ⟨i,rfl⟩ := a.coupons.surjective j
    rw [qq,← a.coupon_ports,← b.coupon_ports]; exact M.coupon_attachments i e
  · intro j e; obtain ⟨i,rfl⟩ := a.coupons.surjective j
    rw [qq,← a.coupon_boundary,← b.coupon_boundary]; exact M.coupon_boundary i e
  · intro j; obtain ⟨i,rfl⟩ := a.coupons.surjective j
    rw [qq]; exact (a.coupon_color i).symm.trans ((M.coupon_color i).trans (b.coupon_color _))

namespace ColoredSurgeryProjection

variable {m : ℕ} {P : SurgeryPair C m} {color : Fin m → C} (p q : ColoredSurgeryProjection P color)

private theorem retained_eq_image : p.retained.surface.support = p.image.surface.support :=
  Subset.antisymm (mapsTo_support_of_matching p.match_retained.symm) (mapsTo_support_of_matching p.match_retained)

private theorem support_cases {x : Space} (hx : x ∈ p.whole.surface.support) :
    x ∈ p.image.surface.support ∨ ∃ i, x ∈ (p.alignedAnnulus i).support := by
  rw [← p.retained_eq_image]
  rcases hx with (h|h)|h
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := p.pieces.bands.surjective j
    exact Or.inl (p.retained.surface.band_subset i (p.pieces.band_eq i ▸ hj))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := p.pieces.annuli.surjective j
    cases i with
    | inl i => exact Or.inl (p.retained.surface.annulus_subset i (p.pieces.annulus_eq i ▸ hj))
    | inr i => exact Or.inr ⟨i,p.support_alignedAnnulus i ▸ hj⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := p.pieces.coupons.surjective j
    exact Or.inl (p.retained.surface.coupon_subset i (p.pieces.coupon_eq i ▸ hj))

private theorem image_matching (I : AmbientIsotopy)
    (he : ∀ x ∈ P.graph.surface.support, I.endpoint (p.ambient.forward (1,x)) = q.ambient.forward (1,x)) :
    Nonempty (ColoredMatching I p.image q.image) := by
  let R := p.transport
  let S := q.transport
  apply ColoredReplacement.nonempty_coloredMatching I
  refine { bands := R.bands.symm.trans S.bands,annuli := R.annuli.symm.trans S.annuli,
           coupons := R.coupons.symm.trans S.coupons,band_patch := ?_,band_direction := ?_,band_color := ?_,
           annulus_patch := ?_,annulus_direction := ?_,annulus_color := ?_,coupon_patch := ?_,
           coupon_boundary := ?_,coupon_color := ?_ }
  · intro j u hu; obtain ⟨i,rfl⟩ := R.bands.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,S.band_patch i u hu,R.band_patch i u hu]
    exact (he _ (P.graph.surface.band_subset i ⟨u,hu,rfl⟩)).symm
  · intro j; obtain ⟨i,rfl⟩ := R.bands.surjective j
    simpa using (R.band_direction i).symm.trans (S.band_direction i)
  · intro j; obtain ⟨i,rfl⟩ := R.bands.surjective j
    simpa using (R.band_color i).symm.trans (S.band_color i)
  · intro j u hu; obtain ⟨i,rfl⟩ := R.annuli.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,S.annulus_patch i u hu,R.annulus_patch i u hu]
    exact (he _ (P.graph.surface.annulus_subset i ⟨u,hu,rfl⟩)).symm
  · intro j; obtain ⟨i,rfl⟩ := R.annuli.surjective j
    simpa using (R.annulus_direction i).symm.trans (S.annulus_direction i)
  · intro j; obtain ⟨i,rfl⟩ := R.annuli.surjective j
    simpa using (R.annulus_color i).symm.trans (S.annulus_color i)
  · intro j u hu; obtain ⟨i,rfl⟩ := R.coupons.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,S.coupon_patch i u hu,R.coupon_patch i u hu]
    exact (he _ (P.graph.surface.coupon_subset i ⟨u,hu,rfl⟩)).symm
  · intro j e; obtain ⟨i,rfl⟩ := R.coupons.surjective j
    simpa using (R.coupon_boundary i e).symm.trans (S.coupon_boundary i e)
  · intro j; obtain ⟨i,rfl⟩ := R.coupons.surjective j
    change HEq _ (q.image.couponColor (S.coupons (R.coupons.symm (R.coupons i))))
    rw [R.coupons.symm_apply_apply]
    exact (R.coupon_color i).symm.trans (S.coupon_color i)

/-- The entire colored ribbon surfaces of arbitrary projections of the same
colored surgery pair are ambient-isotopic relative to the boundary planes. -/
theorem ambientIsotopic : AmbientIsotopic p.whole q.whole := by
  obtain ⟨J,graph,annuli⟩ := p.exists_spaceIsotopy_comparing q
  have included (r : ColoredSurgeryProjection P color) : r.image.surface.support ⊆ r.whole.surface.support :=
    r.retained_eq_image ▸ r.pieces.support_subset
  have ann (r : ColoredSurgeryProjection P color) (i) : (r.alignedAnnulus i).support ⊆ r.whole.surface.support :=
    r.support_alignedAnnulus i ▸ r.whole.surface.annulus_subset _
  obtain ⟨I,agree⟩ := J.exists_ambientIsotopy_eqOn p.whole.surface.isCompact
    (fun _ hx ↦ p.whole.surface.height_mem_Ioo_of_closed hx) (fun x hx ↦ by
      apply q.whole.surface.height_mem_Ioo_of_closed
      rcases p.support_cases hx with old|⟨i,u,hu,rfl⟩
      · rw [← p.transport.image_support] at old
        obtain ⟨v,hv,rfl⟩ := old
        rw [graph _ hv]; exact included q (q.transport.image_support ▸ mem_image_of_mem _ hv)
      · rw [annuli i u hu]; exact ann q i ⟨u,hu,rfl⟩)
  obtain ⟨M⟩ := p.image_matching q I (fun x hx ↦
    (agree (included p (p.transport.image_support ▸ mem_image_of_mem _ hx))).trans (graph x hx))
  let N := (p.match_retained.symm.trans M).trans q.match_retained
  refine ⟨_,extendMatching p.pieces q.pieces N (fun i ↦ ?_)⟩
  let A := p.alignedAnnulus i
  let B := q.alignedAnnulus i
  have chart : EqOn B.param (I.endpoint ∘ A.param) unitSquare := fun u hu ↦
    ((agree (ann p i ⟨u,hu,rfl⟩)).trans (annuli i u hu)).symm
  have surf := orientedSupport_eq_of_transported_chart I (fun x hx ↦ p.whole.surface.in_slab x (ann p i hx)) chart
  have inc (r : ColoredSurgeryProjection P color) : (r.alignedAnnulus i).increasing = true := by
    unfold alignedAnnulus
    cases h : (r.whole.surface.annulus (r.pieces.annuli (.inr i))).increasing <;> simp [Annulus.changeAngle,Annulus.reverseCoordinates,h]
  have bd : I.endpoint '' A.directedBoundary = B.directedBoundary := by
    simp only [Annulus.directedBoundary,A,B,inc,↓reduceIte,SmoothPatch.base,image_image]
    exact image_congr fun s hs ↦ (chart ⟨hs,by norm_num [Base.coordinate]⟩).symm
  dsimp only
  rw [← p.orientedSupport_alignedAnnulus,← q.orientedSupport_alignedAnnulus,
    ← p.directedBoundary_alignedAnnulus,← q.directedBoundary_alignedAnnulus]
  exact ⟨surf,bd,(p.matches_color i).trans (q.matches_color i).symm⟩

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- Equal absolute framings and the common colored input pair suffice for
equality of evaluations under the closed isotopy-to-word implication. -/
theorem value_eq (F : TuraevColors K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization → WordEquiv true d.readWord e.readWord) :
    p.value F = q.value F := value_eq_of_ambientIsotopic F complete p q (p.ambientIsotopic q)

end ColoredSurgeryProjection
end Turaev94.KirbyCalculus
