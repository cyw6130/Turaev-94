/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalDrawings
public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalExterior
public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalLongitude
public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalNeighborhood
import all Turaev94.KirbyCalculus.InvarianceProofs.ProjectionComparison
import Turaev94.KirbyCalculus.InvarianceProofs.AdjoinFramedAnnuli
import Turaev94.KirbyCalculus.InvarianceProofs.SlabPosition

/-!
# Simultaneous colored models for the incoming and outgoing framed links

The old graph and every annulus except the moving one can be held literally
in common. A single placement takes the pants, longitude and both families of
ribbons to the open slab. For each coloring, adjoining the indicated annuli
there realizes the isotopy class measured by its own surgery projection.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

/-- A common placement of the two framed links and the pants. Both ribbon
families use the original component labels. The local region contains all
moving and stationary ribbons on both sides and misses every spectator. -/
structure HandleSlide.FramedPosition (h : HandleSlide P Q) where
  before : Fin m → Annulus
  after : Fin m → Annulus
  unchanged : ∀ i, i ≠ h.moving → after i = before i
  width : Fin m → ℝ
  width_pos : ∀ i, 0 < width i
  before_chart : ∀ i u, u ∈ unitSquare → (before i).param u =
    P.link.ribbonStrip i (P.link.framing i - P.link.writhe i) (u.1,width i * (u.2-1/2))
  after_chart : ∀ i u, u ∈ unitSquare → (after i).param u =
    Q.link.ribbonStrip (h.components i) (Q.link.framing (h.components i) -
      Q.link.writhe (h.components i)) (u.1,width i * (u.2-1/2))
  region : Set Space
  isOpen_region : IsOpen region
  support_subset : h.support ⊆ region
  disjoint_graph : Disjoint region P.graph.surface.support
  active : ∀ i, i = h.moving ∨ i = h.stationary → (before i).support ∪ (after i).support ⊆ region
  spectators : ∀ i, i ≠ h.moving → i ≠ h.stationary → Disjoint region (before i).support
  pants_stationary : Disjoint (h.pants.chart '' pantsDomain) (before h.stationary).support
  stationary_collar : ∃ (D : Annulus) (R : SpaceIsotopy), D.increasing = true ∧
    (∀ u, D.param u = h.annulus.param (u.1,u.2/4)) ∧
    (∀ u ∈ unitSquare, R.forward (1,D.param u) = (before h.stationary).param u) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ h.pants.chart '' pantsDomain ∪ P.graph.surface.support, R.forward (t,x) = x) ∧
    ∀ i, i ≠ h.stationary → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (before i).support ∪ (after i).support,
      R.forward (t,x) = x
  placement : SpaceIsotopy
  fixes_graph : ∀ t x, x ∈ P.graph.surface.support → placement.forward (t,x) = x
  in_slab : ∀ x ∈ h.support ∪ (⋃ i, (before i).support) ∪ (⋃ i, (after i).support),
    (placement.forward (1,x)).2.2 ∈ Ioo (0 : ℝ) 1

private theorem exists_placed_union {c : Fin m → C} (p : ColoredSurgeryProjection P c)
    (A : Fin m → Annulus) (inc : ∀ i, (A i).increasing = true) (U J : SpaceIsotopy)
    (graph : ∀ x ∈ P.graph.surface.support, U.forward (1,p.ambient.forward (1,x)) = x)
    (chart : ∀ i u, u ∈ unitSquare → U.forward (1,(p.alignedAnnulus i).param u) = (A i).param u)
    (fixed : ∀ x ∈ P.graph.surface.support, J.forward (1,x) = x)
    (inside : ∀ i x, x ∈ (A i).support → (J.forward (1,x)).2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (G : ColoredRibbonSurface C [] []) (parts : AdjoinedAnnuli P.graph G m),
      G.isotopyClass = p.whole.isotopyClass ∧ ∀ i, let a := parts.annuli (.inr i)
        G.surface.annulus a = J.mapAnnulus (A i) ∧ G.annulusColor a = c i := by
  let ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let f (x : Space) := J.forward (1,U.forward (1,x))
  have inj : Injective f := (show LeftInverse (fun x ↦ (U.trans J).backward (1,x)) f from (U.trans J).left_inv 1 ht).injective
  have supp i : (J.mapAnnulus (A i)).support =
      f '' (p.whole.surface.annulus (p.pieces.annuli (.inr i))).support := by
    rw [← p.support_alignedAnnulus, SmoothPatch.support, SmoothPatch.support, image_image]
    exact image_congr fun u hu ↦ congrArg (fun x ↦ J.forward (1,x)) (chart i u hu).symm
  have undo x (hx : x ∈ P.graph.surface.support) : f (p.ambient.forward (1,x)) = x := by
    change J.forward (1,U.forward (1,p.ambient.forward (1,x))) = _
    rw [graph x hx,fixed x hx]
  obtain ⟨G,parts,ann⟩ := AdjoinedAnnuli.exists_union P.graph (fun i ↦ J.mapAnnulus (A i)) c
    (fun i j ne ↦ by
      dsimp only
      rw [supp,supp]
      exact disjoint_image_of_injective inj
        (p.whole.surface.disjoint_annuli ((p.pieces.annuli.injective.comp Sum.inr_injective).ne ne)))
    (fun i ↦ by
      rw [supp,disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ old
      have eq := inj (undo (f x) old)
      have retained := mapsTo_support_of_matching p.match_retained
        (p.transport.image_support ▸ mem_image_of_mem _ old)
      exact disjoint_left.mp (p.pieces.disjoint_adjoined_annulus i) (eq ▸ retained) hx)
    (fun i x hx ↦ by
      obtain ⟨u,hu,rfl⟩ := hx
      exact inside i _ ⟨u,hu,rfl⟩)
  refine ⟨G,parts,p.isotopyClass_eq_of_framed_model parts (U.trans J).symm ?_ ?_,ann⟩
  · intro x hx
    exact ((congrArg (fun z ↦ (U.trans J).backward (1,z)) (undo x hx)).symm).trans
      ((U.trans J).left_inv 1 ht _)
  · intro i
    obtain ⟨geom,col⟩ := ann i
    dsimp only
    rw [geom]
    refine ⟨col,inc i,fun u hu ↦ ?_⟩
    change U.backward (1,J.backward (1,J.forward (1,(A i).param u))) = _
    rw [J.left_inv 1 ht,← chart i u hu,U.left_inv 1 ht]

/-- All choices of surgery drawings in a finite nonempty family admit the
same placement of the pants and the same framed ribbons. The two model
surfaces for each pair of colorings realize its two closed isotopy classes. -/
theorem HandleSlide.exists_framedPosition (h : HandleSlide P Q)
    {T : Type*} [Nonempty T] [Fintype T] {c d : T → Fin m → C}
    (p : (j : T) → ColoredSurgeryProjection P (c j))
    (q : (j : T) → ColoredSurgeryProjection Q (d j)) :
    ∃ S : h.FramedPosition, ∀ j,
      ∃ (G H : ColoredRibbonSurface C [] []) (a : AdjoinedAnnuli P.graph G m)
        (b : AdjoinedAnnuli Q.graph H m),
        G.isotopyClass = (p j).whole.isotopyClass ∧ H.isotopyClass = (q j).whole.isotopyClass ∧
        ∀ i, let x := a.annuli (.inr i); let y := b.annuli (.inr (h.components i))
          G.surface.annulus x = S.placement.mapAnnulus (S.before i) ∧ G.annulusColor x = c j i ∧
          H.surface.annulus y = S.placement.mapAnnulus (S.after i) ∧ H.annulusColor y = d j (h.components i) := by
  classical
  obtain ⟨U,V,opU,opV,supportU,graphV,coresV,sep⟩ := h.exists_disjoint_support_neighborhoods
  obtain ⟨D,dirD,paramD,straightD⟩ := h.exists_stationaryCollar_straightening
  obtain ⟨sD,Dann,Dpants⟩ := h.quarterCollar_subset_disjoint D paramD
  obtain ⟨N,M,opN,opM,DN,pantsM,apart⟩ := normal_separation D.isCompact_support.isClosed
    h.pants.isCompact_image.isClosed Dpants
  obtain ⟨γ,hγ,collarSize⟩ := straightD (U ∩ N) (opU.inter opN)
    (subset_inter (Dann.trans (subset_union_right.trans supportU)) DN)
  let W (i : Fin m) := if i = h.moving then U ∩ M else if i = h.stationary then U ∩ N else V
  have op (i) : IsOpen (W i) := by
    dsimp [W]
    split
    · exact opU.inter opM
    · split
      · exact opU.inter opN
      · exact opV
  have oldCore (i) : range (P.link.curve i) ⊆ W i := by
    by_cases hm : i = h.moving
    · subst i
      simpa only [W,ite_true] using subset_inter (h.moving_subset_support.trans supportU)
        (h.moving_subset_pants.trans pantsM)
    · by_cases hs : i = h.stationary
      · subst i
        simpa only [W,ite_eq_right hm,ite_true] using subset_inter (h.stationary_subset_support.trans supportU) (sD.trans DN)
      · simpa only [W,ite_eq_right hm,ite_eq_right hs] using coresV i hm hs
  have newCore (i) : range (Q.link.curve (h.components i)) ⊆ W i := by
    by_cases hi : i = h.moving
    · subst i
      simpa only [W,ite_true] using subset_inter (h.slid_subset_support.trans supportU) (h.slid_subset_pants.trans pantsM)
    · rw [funext (h.curves_eq i hi)]
      exact oldCore i
  choose α hα oldSize using fun i ↦ P.link.exists_width_ribbonStrip_subset i
    (P.link.framing i - P.link.writhe i) (op i) (oldCore i)
  choose β hβ newSize using fun i ↦ Q.link.exists_width_ribbonStrip_subset (h.components i)
    (Q.link.framing (h.components i) - Q.link.writhe (h.components i)) (op i) (newCore i)
  obtain ⟨δ,hδ,all⟩ := h.exists_common_framed_strips p q
  let ε (i : Fin m) := min (δ i) (min (α i) (min (β i) γ))
  have pos (i) : 0 < ε i := lt_min (hδ i) (lt_min (hα i) (lt_min (hβ i) hγ))
  choose L R fixed oldChart newChart same using all ε (fun i ↦ ⟨pos i,min_le_left ..⟩)
  let j₀ : T := Classical.arbitrary T
  let A (i : Fin m) := (L j₀).mapAnnulus ((p j₀).alignedAnnulus i)
  let B (i : Fin m) := if i = h.moving then
    (R j₀).mapAnnulus ((q j₀).alignedAnnulus (h.components i)) else A i
  have old (i u) (hu : u ∈ unitSquare) : (A i).param u = _ := oldChart j₀ i u hu
  have new (i u) (hu : u ∈ unitSquare) : (B i).param u = Q.link.ribbonStrip (h.components i)
      (Q.link.framing (h.components i) - Q.link.writhe (h.components i)) (u.1,ε i * (u.2-1/2)) := by
    dsimp only [B]
    split
    · exact newChart j₀ i u hu
    next hi => exact (same j₀ i hi u hu).trans (newChart j₀ i u hu)
  have subA i : (A i).support ⊆ W i := by
    rintro _ ⟨u,hu,rfl⟩
    rw [old i u hu]
    exact oldSize i (ε i) (pos i) ((min_le_right ..).trans (min_le_left ..)) u hu
  have subB i : (B i).support ⊆ W i := by
    rintro _ ⟨u,hu,rfl⟩
    rw [new i u hu]
    exact newSize i (ε i) (pos i) ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))) u hu
  have widths (i) : ε i ≤ γ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨L₀,fixL,collar⟩ := collarSize _ (pos h.stationary) (widths _)
  have strips i := union_subset (subA i) (subB i)
  have moved : (A h.moving).support ∪ (B h.moving).support ⊆ U ∩ M := by
    simpa only [W,ite_true] using strips h.moving
  have stationary : (A h.stationary).support ∪ (B h.stationary).support ⊆ U ∩ N := by
    simpa only [W,ite_eq_right h.different.symm,ite_true] using strips h.stationary
  have rest i (hm : i ≠ h.moving) (hs : i ≠ h.stationary) : (A i).support ∪ (B i).support ⊆ V := by
    simpa only [W,ite_eq_right hm,ite_eq_right hs] using strips i
  obtain ⟨J,fixJ,_,inside⟩ := P.exists_isotopy_into_openSlab _
    ((h.isCompact_support.union (isCompact_iUnion fun i ↦ (A i).isCompact_support)).union
      (isCompact_iUnion fun i ↦ (B i).isCompact_support))
  let S : h.FramedPosition := {
    before := A, after := B, unchanged := fun i hi ↦ ite_eq_right hi
    width := ε, width_pos := pos, before_chart := old, after_chart := new
    region := U, isOpen_region := opU, support_subset := supportU, disjoint_graph := sep.mono_right graphV
    active := fun i hi ↦ by
      rcases hi with rfl | rfl
      · exact moved.trans inter_subset_left
      · exact stationary.trans inter_subset_left
    spectators := fun i hm hs ↦ sep.mono_right (subset_union_left.trans (rest i hm hs))
    pants_stationary := apart.symm.mono pantsM (subset_union_left.trans (stationary.trans inter_subset_right))
    stationary_collar := ⟨D,L₀,dirD,paramD,fun u hu ↦ (collar u hu).trans (old _ u hu).symm,
      fun t ht x hx ↦ fixL t ht x (fun bad ↦ hx.elim
        (fun pants ↦ disjoint_left.mp apart bad.2 (pantsM pants))
        (fun graph ↦ disjoint_left.mp sep bad.1 (graphV graph))),
      fun i hs t ht x hx ↦ fixL t ht x (fun bad ↦ by
        by_cases hm : i = h.moving
        · subst i; exact disjoint_left.mp apart bad.2 (moved hx).2
        · exact disjoint_left.mp sep bad.1 (rest i hm hs hx))⟩
    placement := J, fixes_graph := fixJ, in_slab := inside }
  have inc {Z : SurgeryPair C m} {v : Fin m → C} (r : ColoredSurgeryProjection Z v) (i) :
      (r.alignedAnnulus i).increasing = true := by
    unfold ColoredSurgeryProjection.alignedAnnulus
    cases e : (r.whole.surface.annulus (r.pieces.annuli (.inr i))).increasing <;>
      simp [Annulus.changeAngle,Annulus.reverseCoordinates,e]
  refine ⟨S,fun j ↦ ?_⟩
  obtain ⟨G,a,hG,ga⟩ := exists_placed_union (p j) A (fun i ↦ inc (p j₀) i) (L j) J
    (fun x hx ↦ (fixed j x hx).1) (fun i u hu ↦ (oldChart j i u hu).trans (old i u hu).symm)
    (fixJ 1) (fun i x hx ↦ inside x (.inl (.inr (mem_iUnion.mpr ⟨i,hx⟩))))
  obtain ⟨H,b,hH,hb⟩ := exists_placed_union (q j) (B ∘ h.components.symm) (fun k ↦ by
    dsimp only [Function.comp_apply,B]
    split
    · exact inc (q j₀) _
    · exact inc (p j₀) _) (R j) J
    (fun x hx ↦ (fixed j x (h.graph_eq ▸ hx)).2) (fun k u hu ↦ by
      obtain ⟨i,rfl⟩ := h.components.surjective k
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        (newChart j i u hu).trans (new i u hu).symm)
    (fun x hx ↦ fixJ 1 x (h.graph_eq ▸ hx))
    (fun k x hx ↦ inside x (.inr (mem_iUnion.mpr ⟨h.components.symm k,hx⟩)))
  refine ⟨G,H,a,b,hG,hH,fun i ↦ ⟨(ga i).1,(ga i).2,?_,(hb _).2⟩⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (hb (h.components i)).1

end Turaev94.KirbyCalculus
