/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.DirectedAnnulusCharts
public import Turaev94.KirbyCalculus.InvarianceProofs.FramedRibbonNeighborhood
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Simultaneous comparison of the surgery neighborhoods

Compare two diagrams in the original Euclidean coordinates of the pair.
Each projection can be straightened inside its own disjoint neighborhoods
fixing the old graph. A common choice of the small widths makes the two
terminal parametrized ribbons agree on their full closed squares.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function Filter Topology

private theorem image_of_numbered_pieces {α β : Type*} (e : α ≃ β) (f : Space → Space)
    (a : α → Set Space) (b : β → Set Space) (h : ∀ i, f '' a i = b (e i)) :
    f '' (⋃ i, a i) = ⋃ j, b j := by
  rw [image_iUnion]
  simp_rw [h]
  exact e.surjective.iUnion_comp b

/-- The endpoint of a chartwise replacement maps the whole source support
onto the whole target support. -/
theorem ColoredReplacement.image_support {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G H : ColoredRibbonSurface C [] []} {f : Space → Space}
    (T : ColoredReplacement (fun x y ↦ y = f x) G H) : f '' G.surface.support = H.surface.support := by
  have image {A B : SmoothPatch} (he : EqOn B.param (f ∘ A.param) unitSquare) : f '' A.support = B.support := by
    rw [SmoothPatch.support,image_image]
    exact image_congr (fun _ hp ↦ (he hp).symm)
  unfold RibbonPieces.support
  rw [image_union,image_union,image_of_numbered_pieces T.bands f _ (fun i ↦ (H.surface.band i).support)
    (fun b ↦ image (fun _ hp ↦ T.band_patch b _ hp)),
    image_of_numbered_pieces T.annuli f _ (fun i ↦ (H.surface.annulus i).support) (fun a ↦ image (fun _ hp ↦ T.annulus_patch a _ hp)),
    image_of_numbered_pieces T.coupons f _ (fun i ↦ (H.surface.coupon i).support) (fun q ↦ image (fun _ hp ↦ T.coupon_patch q _ hp))]

namespace ColoredSurgeryProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ} {P : SurgeryPair C m}
    {color : Fin m → C} (p : ColoredSurgeryProjection P color)

/-- A chart for the sliced surgery piece aligned to the directed input
coordinate. It represents the same oriented and marked embedded annulus. -/
noncomputable def alignedAnnulus (i : Fin m) : Annulus :=
  let A := p.whole.surface.annulus (p.pieces.annuli (.inr i))
  (if A.increasing then A else A.reverseCoordinates).changeAngle (p.reparam i)

theorem orientedSupport_alignedAnnulus (i : Fin m) :
    (p.alignedAnnulus i).orientedSupport = (p.whole.surface.annulus (p.pieces.annuli (.inr i))).orientedSupport := by
  unfold alignedAnnulus
  rw [Annulus.orientedSupport_changeAngle]
  split
  · rfl
  · exact Annulus.orientedSupport_reverseCoordinates _

theorem support_alignedAnnulus (i : Fin m) :
    (p.alignedAnnulus i).support = (p.whole.surface.annulus (p.pieces.annuli (.inr i))).support := by
  have h := support_image_of_annulus_matching (I := AmbientIsotopy.refl) (A := p.alignedAnnulus i)
    (B := p.whole.surface.annulus (p.pieces.annuli (.inr i)))
    (by rw [AmbientIsotopy.tangentEndpoint_refl,image_id,p.orientedSupport_alignedAnnulus])
  exact (Set.image_id' _).symm.trans h


theorem directedBoundary_alignedAnnulus (i : Fin m) :
    (p.alignedAnnulus i).directedBoundary = (p.whole.surface.annulus (p.pieces.annuli (.inr i))).directedBoundary := by
  let A := p.whole.surface.annulus (p.pieces.annuli (.inr i))
  let B := if A.increasing then A else A.reverseCoordinates
  change ((B.changeAngle (p.reparam i)).base (if B.increasing then .bottom else .top)) = A.directedBoundary
  rw [Annulus.base_changeAngle]
  change B.directedBoundary = _
  dsimp only [B]
  split
  · rfl
  · exact Annulus.directedBoundary_reverseCoordinates _

private theorem advancing (i : Fin m) :
    (fun x ↦ p.ambient.forward (1,x)) '' (p.pulledBackAnnulus i).support = (p.alignedAnnulus i).support := by
  rw [SmoothPatch.support,image_image]
  exact image_congr (fun u _ ↦ p.ambient.right_inv 1 ⟨zero_le_one,le_rfl⟩ ((p.alignedAnnulus i).param u))

private theorem pulledBack_linking (i : Fin m) :
    ((p.pulledBackAnnulus i).parallelCurve ⟨1,zero_le_one,le_rfl⟩).HasLinkingNumber
      ((p.pulledBackAnnulus i).parallelCurve ⟨0,le_rfl,zero_le_one⟩) (P.link.framing i) := by
  rw [p.parallelCurve_pulledBackAnnulus,p.parallelCurve_pulledBackAnnulus]
  apply p.hasLinkingNumber_pulledBackParallel
  cases h : (p.whole.surface.annulus (p.pieces.annuli (.inr i))).increasing
  all_goals
    simp only [Bool.false_eq_true,↓reduceIte]
    intro eq
    have he := congrArg (fun x : Icc (0 : ℝ) 1 ↦ x.val) eq
    norm_num at he


private theorem exists_uniform_straightening :
    ∃ δ : Fin m → ℝ, (∀ i, 0 < δ i) ∧ ∀ ε : Fin m → ℝ, (∀ i, 0 < ε i ∧ ε i ≤ δ i) →
      ∃ J : SpaceIsotopy, (∀ p ∈ P.graph.surface.support, J.forward (1,p) = p) ∧
        ∀ i u, u ∈ unitSquare → J.forward (1,(p.pulledBackAnnulus i).param u) =
          P.link.ribbonStrip i (P.link.framing i - P.link.writhe i) (u.1,ε i*(u.2-1/2)) := by
  let A := p.pulledBackAnnulus
  let f (x : Space) := p.ambient.forward (1,x)
  have source (i : Fin m) : MapsTo f (A i).support (p.whole.surface.annulus (p.pieces.annuli (.inr i))).support :=
    image_subset_iff.mp (by rw [show f '' (A i).support = _ from p.advancing i,p.support_alignedAnnulus])
  have old : MapsTo f P.graph.surface.support p.retained.surface.support :=
    fun _ hx ↦ mapsTo_support_of_matching p.match_retained ((image_subset_iff.mp p.transport.image_support.le) hx)
  have dis : Pairwise fun i j ↦ Disjoint (A i).support (A j).support := fun i j ne ↦ disjoint_left.mpr fun _ hi hj ↦
    disjoint_left.mp (p.whole.surface.disjoint_annuli ((p.pieces.annuli.injective.comp Sum.inr_injective).ne ne)) (source i hi) (source j hj)
  have nh : Pairwise fun i j ↦ Disjoint (𝓝ˢ (A i).support) (𝓝ˢ (A j).support) := fun i j ne ↦
    disjoint_nhdsSet_nhdsSet (A i).isCompact_support.isClosed (A j).isCompact_support.isClosed (dis ne)
  obtain ⟨V,nb,sep⟩ := nh.exists_mem_filter_basis_of_disjoint (fun i ↦ hasBasis_nhdsSet _)
  let U (i : Fin m) := V i ∩ P.graph.surface.supportᶜ
  have op (i) : IsOpen (U i) := (nb i).1.inter P.graph.surface.isCompact.isClosed.isOpen_compl
  have inside (i) : (A i).support ⊆ U i := fun x hx ↦ ⟨(nb i).2 hx,fun hg ↦
    disjoint_left.mp (p.pieces.disjoint_adjoined_annulus i) (old hg) (source i hx)⟩
  choose δ pos all using fun i ↦ P.link.exists_isotopy_to_framed_strip i (A i)
    (p.pulledBackAnnulus_core i) (p.pulledBack_linking i) (op i) (inside i)
  refine ⟨δ,pos,fun ε bounds ↦ ?_⟩
  choose L fix act using fun i ↦ all i (ε i) (bounds i).1 (bounds i).2
  obtain ⟨J,out,active⟩ := SpaceIsotopy.exists_of_pairwise_disjoint_motions
    (fun i j ne ↦ (sep ne).mono (inter_subset_left (t := P.graph.surface.supportᶜ)) inter_subset_left) L fix
  exact ⟨J,fun x hx ↦ out x (fun h ↦ by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hi.2 hx),
    fun i u hu ↦ (active i _ (inside i ⟨u,hu,rfl⟩)).trans (act i u hu)⟩

/-- A simultaneous Euclidean motion matches the transported old graph and
every directed, parametrized surgery ribbon of two projections of the same pair. -/
theorem exists_spaceIsotopy_comparing (q : ColoredSurgeryProjection P color) :
    ∃ J : SpaceIsotopy,
      (∀ x ∈ P.graph.surface.support, J.forward (1,p.ambient.forward (1,x)) = q.ambient.forward (1,x)) ∧
      ∀ i u, u ∈ unitSquare → J.forward (1,(p.alignedAnnulus i).param u) = (q.alignedAnnulus i).param u := by
  obtain ⟨d,hd,first⟩ := p.exists_uniform_straightening
  obtain ⟨e,he,second⟩ := q.exists_uniform_straightening
  let ε (i : Fin m) := min (d i) (e i)
  have pos (i) : 0 < ε i := lt_min (hd i) (he i)
  obtain ⟨A,old,act⟩ := first ε (fun i ↦ ⟨pos i,min_le_left ..⟩)
  obtain ⟨B,old',act'⟩ := second ε (fun i ↦ ⟨pos i,min_le_right ..⟩)
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let J := ((p.ambient.symm.trans A).trans B.symm).trans q.ambient
  have endpoint (x) : J.forward (1,x) = q.ambient.forward (1,B.backward (1,A.forward (1,p.ambient.backward (1,x)))) := rfl
  refine ⟨J,fun x hx ↦ ?_,fun i u hu ↦ ?_⟩
  · rw [endpoint,p.ambient.left_inv 1 ht,old x hx,← old' x hx,B.left_inv 1 ht,old' x hx]
  · rw [endpoint]
    change q.ambient.forward (1,B.backward (1,A.forward (1,(p.pulledBackAnnulus i).param u))) = _
    rw [act i u hu,← act' i u hu,B.left_inv 1 ht]
    exact q.ambient.right_inv 1 ht _

end ColoredSurgeryProjection
end Turaev94.KirbyCalculus
