/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.RelativeCoreMotion
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularOrientation
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink

/-!
# Simultaneous alignment of the parametrized surgery cores

Transport the middle circle of each input chart to its common directed
boundary with the sliced chart and back to the sliced middle circle. A local
depth displacement makes the matching isotopy stationary on both boundary circles. All motions take
place in disjoint neighborhoods away from the retained graph.
The boundary orientation gives the positive change of angular coordinates.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory TauCeti RibbonGraphs KirbyCalculus Set Function Filter Topology Real

namespace KirbyCalculus

/-- Identity matching sends every retained surface point to the matched surface. -/
theorem mapsTo_support_of_matching {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {G H : ColoredRibbonSurface C [] []} (M : ColoredMatching AmbientIsotopy.refl G H) :
    G.surface.support ⊆ H.surface.support := by
  obtain ⟨N,_,bands,annuli,coupons,_⟩ := G.surface.orientation
  have patch {A B : SmoothPatch} (pos : A.positivelyOriented N)
      (eq : AmbientIsotopy.refl.tangentEndpoint '' A.orientedSupport = B.orientedSupport) :
      A.support ⊆ B.support := by
    rw [AmbientIsotopy.tangentEndpoint_refl,image_id] at eq
    rintro p ⟨u,hu,rfl⟩
    have mem : (A.param u,N (A.param u)) ∈ B.orientedSupport := eq ▸ ⟨u,hu,rfl,pos u hu⟩
    obtain ⟨w,hw,he,_⟩ := mem
    exact ⟨w,hw,he⟩
  rintro _ ((h|h)|h)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact H.surface.band_subset _ (patch (bands _) (M.band_surface i) hi)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact H.surface.annulus_subset _ (patch (annuli _) (M.annulus_surface i) hi)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact H.surface.coupon_subset _ (patch (coupons _) (M.coupon_surface i) hi)

/-- Combine prescribed local motions on pairwise disjoint regions into one Euclidean isotopy. -/
theorem SpaceIsotopy.exists_eqOn_pairwise_disjoint_motions {m : ℕ} {U : Fin m → Set Space}
    (disjoint : Pairwise fun i j ↦ Disjoint (U i) (U j)) (L : Fin m → SpaceIsotopy)
    (fix : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ U i, (L i).forward (t,p) = p) :
    ∃ J : SpaceIsotopy, ∀ t ∈ Icc (0 : ℝ) 1, (∀ p ∉ ⋃ i, U i, J.forward (t,p) = p) ∧
      ∀ i p, p ∈ U i → J.forward (t,p) = (L i).forward (t,p) := by
  classical
  have maps (t : ℝ) (ht : t ∈ Icc 0 1) (i) : MapsTo (fun p ↦ (L i).forward (t,p)) (U i) (U i) := by
    intro p hp
    by_contra no
    have inv : LeftInverse (fun x ↦ (L i).backward (t,x)) (fun x ↦ (L i).forward (t,x)) := (L i).left_inv t ht
    have he : (L i).forward (t,p) = p := inv.injective (fix i t ht _ no)
    apply no
    change (L i).forward (t,p) ∈ U i
    rw [he]
    exact hp
  have build (S : Finset (Fin m)) : ∃ J : SpaceIsotopy, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ p, (∀ i ∈ S, p ∉ U i) → J.forward (t,p) = p) ∧
      ∀ i ∈ S, ∀ p ∈ U i, J.forward (t,p) = (L i).forward (t,p) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨SpaceIsotopy.refl,fun _ _ ↦ ⟨fun _ _ ↦ rfl,fun i hi ↦ (Finset.notMem_empty i hi).elim⟩⟩
    | @insert i S hi ih =>
      obtain ⟨J,eval⟩ := ih
      refine ⟨J.trans (L i),fun t ht ↦ ?_⟩
      obtain ⟨old,act⟩ := eval t ht
      refine ⟨fun p out ↦ ?_,fun j hj p hp ↦ ?_⟩
      · change (L i).forward (t,J.forward (t,p)) = p
        rw [old p (fun j hj ↦ out j (Finset.mem_insert_of_mem hj))]
        exact fix i t ht p (out i (Finset.mem_insert_self ..))
      · rcases Finset.mem_insert.mp hj with rfl | mem
        · change (L j).forward (t,J.forward (t,p)) = _
          rw [old p (fun k hk ↦ disjoint_left.mp (disjoint (fun he : j = k ↦ hi (he ▸ hk))) hp)]
        · change (L i).forward (t,J.forward (t,p)) = _
          rw [act j mem p hp]
          exact fix i t ht _ (disjoint_left.mp (disjoint (fun he : j = i ↦ hi (he ▸ mem))) (maps t ht j hp))
  obtain ⟨J,eval⟩ := build Finset.univ
  refine ⟨J,fun t ht ↦ ?_⟩
  obtain ⟨out,act⟩ := eval t ht
  exact ⟨fun p hp ↦ out p (fun i _ h ↦ hp (mem_iUnion.mpr ⟨i,h⟩)),fun i ↦ act i (Finset.mem_univ _)⟩

/-- Endpoint form of simultaneous motion on pairwise disjoint regions. -/
theorem SpaceIsotopy.exists_of_pairwise_disjoint_motions {m : ℕ} {U : Fin m → Set Space}
    (disjoint : Pairwise fun i j ↦ Disjoint (U i) (U j)) (L : Fin m → SpaceIsotopy)
    (fix : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ U i, (L i).forward (t,p) = p) :
    ∃ J : SpaceIsotopy, (∀ p ∉ ⋃ i, U i, J.forward (1,p) = p) ∧
      ∀ i p, p ∈ U i → J.forward (1,p) = (L i).forward (1,p) := by
  obtain ⟨J,act⟩ := exists_eqOn_pairwise_disjoint_motions disjoint L fix
  exact ⟨J,act 1 ⟨zero_le_one,le_rfl⟩⟩

/-- One ambient isotopy matches the graph, parametrized cores and prescribed
push-offs with a complete slicing of the framed union. -/
theorem SurgeryPair.exists_coloredSurgeryProjection_matching_pushOff {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) (color : Fin m → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (p : ColoredSurgeryProjection P color) (ε : Fin m → ℝ), ∀ i, 0 < ε i ∧
      (fun s ↦ p.ambient.forward (1,P.link.ribbonStrip i (P.link.framing i - P.link.writhe i)
        (s,-ε i / 2))) '' Icc 0 1 = (p.whole.surface.annulus (p.pieces.annuli (.inr i))).directedBoundary := by
  obtain ⟨H,D,d,J,image,retained,parts,A,ε,⟨tr⟩,⟨match'⟩,data⟩ :=
    P.exists_transported_framing_charts color generic
  let B (i : Fin m) := H.surface.annulus (parts.annuli (.inr i))
  have dis : Pairwise fun i j ↦ Disjoint (B i).support (B j).support := fun _ _ ne ↦
    H.surface.disjoint_annuli ((parts.annuli.injective.comp Sum.inr_injective).ne ne)
  have nh : Pairwise fun i j ↦ Disjoint (𝓝ˢ (B i).support) (𝓝ˢ (B j).support) := fun i j ne ↦
    disjoint_nhdsSet_nhdsSet (B i).isCompact_support.isClosed (B j).isCompact_support.isClosed (dis ne)
  obtain ⟨V,nb,sep⟩ := nh.exists_mem_filter_basis_of_disjoint (fun i ↦ hasBasis_nhdsSet _)
  let U (i : Fin m) := V i ∩ retained.surface.supportᶜ
  have op (i) : IsOpen (U i) := (nb i).1.inter retained.surface.isCompact.isClosed.isOpen_compl
  have inside (i) : (B i).support ⊆ U i := fun x hx ↦ ⟨(nb i).2 hx,
    fun hg ↦ disjoint_left.mp (parts.disjoint_adjoined_annulus i) hg hx⟩
  choose L r fix core using fun (i : Fin m) ↦ by
    obtain ⟨bb,_,inc,_,sup,bd,_,_⟩ := data i
    exact (A i).exists_isotopy_matching_directed_cores_rel_boundary (B i) bb (D.annulus_blackboard _)
      inc sup bd (op i) (inside i)
  obtain ⟨K,action⟩ := SpaceIsotopy.exists_eqOn_pairwise_disjoint_motions
    (fun i j ne ↦ (sep ne).mono (inter_subset_left (t := retained.surface.supportᶜ)) inter_subset_left) L
    (fun i t ht x hx ↦ fix i t ht x fun h ↦ hx h.1)
  obtain ⟨stationary,active⟩ := action 1 ⟨zero_le_one,le_rfl⟩
  have fixed (p : Space) (hp : p ∈ image.surface.support) : K.forward (1,p) = p := by
    apply stationary
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hi.2 (mapsTo_support_of_matching match' hp)
  have graph : ColoredReplacement (fun p q ↦ q = K.forward (1,p)) image image := {
    ColoredReplacement.refl image with
    band_patch b u hu := (fixed _ (image.surface.band_subset b ⟨u,hu,rfl⟩)).symm
    annulus_patch a u hu := (fixed _ (image.surface.annulus_subset a ⟨u,hu,rfl⟩)).symm
    coupon_patch q u hu := (fixed _ (image.surface.coupon_subset q ⟨u,hu,rfl⟩)).symm }
  refine ⟨{ whole := H, drawing := D, sliced := d, ambient := J.trans K, image := image
            transport := tr.compMap graph, retained := retained, match_retained := match', pieces := parts
            reparam := r, matches_core := ?_, matches_framing := ?_, matches_color := fun i ↦ (data i).2.2.2.1 },ε,?_⟩
  · intro i t
    obtain ⟨_,_,inc,_,sup,_,matchCore,_⟩ := data i
    change directedCircle (B i) _ = K.forward (1,J.forward (1,P.link.curve i t))
    rw [← matchCore]
    have hit : directedCircle (A i) t ∈ (A i).support := by
      obtain ⟨u,hu,eq⟩ := ((A i).periodic (1/2) (by norm_num)).exists_mem_Ico₀ zero_lt_one (t/(2*π))
      exact ⟨(u,1/2),⟨Ico_subset_Icc_self hu,by norm_num⟩,by simpa [directedCircle,inc] using eq.symm⟩
    rw [active i _ (inside i (sup ▸ hit)),core]
  · intro i
    obtain ⟨_,pos,_,_,sup,bd,_,chart⟩ := data i
    exact annulusWrithe_eq_framing_of_transported_chart P.link i d _ (A i) J pos sup bd chart
  · intro i
    obtain ⟨_,pos,inc,_,_,bd,_,chart⟩ := data i
    refine ⟨pos,?_⟩
    change (fun s ↦ K.forward (1,J.forward (1,P.link.ribbonStrip i _ (s,-ε i / 2)))) '' Icc 0 1 = (B i).directedBoundary
    have imageBd : (fun s ↦ J.forward (1,P.link.ribbonStrip i (P.link.framing i - P.link.writhe i)
        (s,-ε i / 2))) '' Icc 0 1 = (B i).directedBoundary := by
      rw [← bd]
      simp only [Annulus.directedBoundary,inc,↓reduceIte,SmoothPatch.base,Base.coordinate]
      exact image_congr fun s _ ↦ by simpa only [zero_sub,mul_neg,mul_one_div,neg_div] using (chart (s,0)).symm
    rw [← image_image (fun x ↦ K.forward (1,x)) (fun s ↦ J.forward (1,P.link.ribbonStrip i (P.link.framing i - P.link.writhe i) (s,-ε i / 2))),imageBd]
    refine (image_congr (g := id) ?_).trans (image_id _)
    · intro x hx
      have boundary : x ∈ (B i).base .bottom ∪ (B i).base .top := by
        change x ∈ (B i).base (if (B i).increasing then .bottom else .top) at hx
        split at hx
        · exact Or.inl hx
        · exact Or.inr hx
      have support : x ∈ (B i).support := boundary.elim (fun h ↦ (B i).base_subset_support _ h) (fun h ↦ (B i).base_subset_support _ h)
      exact (active i x (inside i support)).trans (fix i 1 ⟨zero_le_one,le_rfl⟩ x (fun h ↦ h.2 boundary))

/-- A completely sliced projection exists for arbitrary surgery colors. -/
theorem SurgeryPair.exists_coloredSurgeryProjection {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) (color : Fin m → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    Nonempty (ColoredSurgeryProjection P color) := by
  obtain ⟨p,_,_⟩ := P.exists_coloredSurgeryProjection_matching_pushOff color generic
  exact ⟨p⟩

/-- Existence for every assignment of simple colors in the Kirby sum. -/
theorem nonempty_coloredSurgeryProjection {K C I : Type*} [CommRing K] [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C]
    [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
    (F : ModularCategory K C I) (generic : ∀ G : ColoredRibbonSurface C [] [],
      ∃ (H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (d : D.SlicedProjection),
        d.realization = G.isotopyClass) :
    ∀ (m : ℕ) (P : SurgeryPair C m) (c : Fin m → I), Nonempty (ColoredSurgeryProjection P (F.obj ∘ c)) :=
  fun _ P c ↦ P.exists_coloredSurgeryProjection (F.obj ∘ c) generic

end KirbyCalculus

end Turaev94
