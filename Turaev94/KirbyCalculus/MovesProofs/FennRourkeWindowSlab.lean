/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowDrawings
public import Turaev94.KirbyCalculus.InvarianceProofs.CompressedPair
import all Turaev94.KirbyCalculus.InvarianceProofs.CompressedPair
import all Turaev94.KirbyCalculus.InvarianceProofs.ProjectionComparison
import all Turaev94.KirbyCalculus.MovesProofs.StabilizationProjection
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowEmpty
import Turaev94.KirbyCalculus.InvarianceProofs.AdjoinFramedAnnuli
import Turaev94.KirbyCalculus.InvarianceProofs.SlabLocalization
import Turaev94.KirbyCalculus.InvarianceProofs.ReplacementMatching

/-!
# The two framed unions in a common open slab

One affine change of height puts both neighborhoods, the retained graphs
and the entire twist cylinder in the middle of the slab. Horizontal disk
sections stay horizontal. Each colored union in these coordinates represents
the isotopy class of its surgery drawing.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function Real

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)}

namespace SurgeryPair.FramedAnnuli

/-- A colored closed surface obtained by transporting the retained graph
and adjoining the specified framed annuli by the same ambient motion. -/
structure PositionedUnion (A : P.FramedAnnuli) (J : SpaceIsotopy) (color : Fin m → C) where
  retained : ColoredRibbonSurface C [] []
  transport : ColoredReplacement (fun x y ↦ y = J.forward (1,x)) P.graph retained
  whole : ColoredRibbonSurface C [] []
  parts : AdjoinedAnnuli retained whole m
  annulus : ∀ i, whole.surface.annulus (parts.annuli (.inr i)) = J.mapAnnulus (A.annulus i)
  annulusColor : ∀ i, whole.annulusColor (parts.annuli (.inr i)) = color i

variable {A : P.FramedAnnuli} {J : SpaceIsotopy} {color : Fin m → C}

private theorem PositionedUnion.support_cases (U : A.PositionedUnion J color) {x}
    (hx : x ∈ U.whole.surface.support) :
    x ∈ U.retained.surface.support ∨ ∃ i, x ∈ (J.mapAnnulus (A.annulus i)).support := by
  rcases hx with (h|h)|h
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := U.parts.bands.surjective j
    exact .inl (U.retained.surface.band_subset i (U.parts.band_eq i ▸ hj))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := U.parts.annuli.surjective j
    cases i with
    | inl i => exact .inl (U.retained.surface.annulus_subset i (U.parts.annulus_eq i ▸ hj))
    | inr i => exact .inr ⟨i,U.annulus i ▸ hj⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := U.parts.coupons.surjective j
    exact .inl (U.retained.surface.coupon_subset i (U.parts.coupon_eq i ▸ hj))

/-- The geometric union has the same closed isotopy class as every colored
surgery projection with the given colors. -/
theorem PositionedUnion.isotopyClass_eq (U : A.PositionedUnion J color) (p : ColoredSurgeryProjection P color) :
    U.whole.isotopyClass = p.whole.isotopyClass := by
  obtain ⟨q,eq,align⟩ := A.exists_projection_aligning p
  rw [← eq]
  let L := J.symm.trans q.ambient
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have endJ (x : Space) : L.forward (1,J.forward (1,x)) = q.ambient.forward (1,x) := by
    change q.ambient.forward (1,J.backward (1,J.forward (1,x))) = _
    rw [J.left_inv 1 ht]
  have included : q.image.surface.support ⊆ q.whole.surface.support :=
    q.retained_eq_image ▸ q.pieces.support_subset
  have onA i u (hu : u ∈ unitSquare) :
      L.forward (1,(J.mapAnnulus (A.annulus i)).param u) = (q.alignedAnnulus i).param u :=
    (endJ _).trans (align i u hu)
  obtain ⟨I,agree⟩ := L.exists_ambientIsotopy_eqOn U.whole.surface.isCompact
    (fun _ hx ↦ U.whole.surface.height_mem_Ioo_of_closed hx) (fun x hx ↦ by
      apply q.whole.surface.height_mem_Ioo_of_closed
      rcases U.support_cases hx with old|⟨i,u,hu,rfl⟩
      · rw [← U.transport.image_support] at old
        obtain ⟨v,hv,rfl⟩ := old
        exact endJ v ▸ included (q.transport.image_support ▸ mem_image_of_mem _ hv)
      · rw [onA i u hu]
        apply q.whole.surface.annulus_subset _
        rw [← q.support_alignedAnnulus]
        exact ⟨u,hu,rfl⟩)
  have back (x y : Space) (eq : x = J.forward (1,y)) : y = J.backward (1,x) := eq ▸ (J.left_inv 1 ht y).symm
  let T := reverseReplacement U.transport
  let inv : ColoredReplacement (fun x y ↦ y = J.backward (1,x)) U.retained P.graph :=
    { T with band_patch := fun i u hu ↦ back _ _ (T.band_patch i u hu)
             annulus_patch := fun i u hu ↦ back _ _ (T.annulus_patch i u hu)
             coupon_patch := fun i u hu ↦ back _ _ (T.coupon_patch i u hu) }
  obtain ⟨M⟩ := ColoredReplacement.nonempty_coloredMatching I
    ((inv.compMap q.transport).ofEqOn (fun _ hx ↦ (agree (U.parts.support_subset hx)).symm))
  apply AmbientIsotopic.isotopyClass_eq
  refine ⟨I,extendMatching U.parts q.pieces (M.trans q.match_retained) (fun i ↦ ?_)⟩
  let B := J.mapAnnulus (A.annulus i)
  have sub : B.support ⊆ U.whole.surface.support := by
    dsimp only [B]
    rw [← U.annulus]
    apply U.whole.surface.annulus_subset
  have chart : EqOn (q.alignedAnnulus i).param (I.endpoint ∘ B.param) unitSquare :=
    fun u hu ↦ ((agree (sub ⟨u,hu,rfl⟩)).trans (onA i u hu)).symm
  have ori := orientedSupport_eq_of_transported_chart I (fun x hx ↦ U.whole.surface.in_slab x (sub hx)) chart
  have inc : (q.alignedAnnulus i).increasing = true := by
    unfold ColoredSurgeryProjection.alignedAnnulus
    cases h : (q.whole.surface.annulus (q.pieces.annuli (.inr i))).increasing <;>
      simp [Annulus.changeAngle,Annulus.reverseCoordinates,h]
  have incB : B.increasing = true := A.increasing i
  have bd : I.endpoint '' B.directedBoundary = (q.alignedAnnulus i).directedBoundary := by
    simp only [Annulus.directedBoundary,incB,inc,↓reduceIte,SmoothPatch.base,image_image]
    exact image_congr fun s hs ↦ (chart ⟨hs,by norm_num [Base.coordinate]⟩).symm
  dsimp only
  rw [U.annulus,← q.orientedSupport_alignedAnnulus,← q.directedBoundary_alignedAnnulus]
  exact ⟨ori,bd,(U.annulusColor i).trans (q.matches_color i).symm⟩

private def carrier (A : P.FramedAnnuli) : Set Space := P.graph.surface.support ∪ ⋃ i, (A.annulus i).support

private theorem compact_carrier (A : P.FramedAnnuli) : IsCompact A.carrier :=
  P.graph.surface.isCompact.union (isCompact_iUnion fun i ↦ (A.annulus i).isCompact_support)

private theorem nonempty_positionedUnion (A : P.FramedAnnuli) {k : ℝ} (hk : 0 < k)
    (middle : ∀ p ∈ A.carrier, k*p.2.2+1/2 ∈ Ioo (1/4 : ℝ) (3/4)) (c : Fin m → C) :
    Nonempty (A.PositionedUnion (SpaceIsotopy.verticalAffine hk (1/2) 0) c) := by
  let J := SpaceIsotopy.verticalAffine hk (1/2) 0
  let f (p : Space) := J.forward (1,p)
  have endpoint (p : Space) : f p = heightMap hk (1/2) 0 p := SpaceIsotopy.verticalAffine_endpoint ..
  have mg (p) (hp : p ∈ P.graph.surface.support) :
      (heightMap hk (1/2) 0 p).2.2 ∈ Ioo (1/4 : ℝ) (3/4) := by
    change k*(p.2.2+0*p.1)+1/2 ∈ _
    simpa only [zero_mul,add_zero] using middle p (.inl hp)
  let G : ColoredRibbonSurface C [] [] :=
    { surface := heightSurface hk (1/2) 0 P.graph.surface mg
      bandColor := P.graph.bandColor
      annulusColor := P.graph.annulusColor
      input_colors i := i.elim0
      output_colors i := i.elim0
      couponColor := P.graph.couponColor }
  let tr : ColoredReplacement (fun x y ↦ y = f x) P.graph G :=
    { bands := Equiv.refl _
      annuli := Equiv.refl _
      coupons := Equiv.refl _
      band_patch := fun _ _ _ ↦ (endpoint _).symm
      band_direction := fun _ ↦ rfl
      band_color := fun _ ↦ rfl
      annulus_patch := fun _ _ _ ↦ (endpoint _).symm
      annulus_direction := fun _ ↦ rfl
      annulus_color := fun _ ↦ rfl
      coupon_patch := fun _ _ _ ↦ (endpoint _).symm
      coupon_boundary := fun _ e ↦ by cases e <;> rfl
      coupon_color := fun _ ↦ HEq.rfl }
  have inj : Injective f := (show LeftInverse (fun p ↦ J.backward (1,p)) f from J.left_inv 1 ⟨zero_le_one,le_rfl⟩).injective
  have image i : (J.mapAnnulus (A.annulus i)).support = f '' (A.annulus i).support := (image_image f (A.annulus i).param unitSquare).symm
  obtain ⟨H,parts,charts⟩ := AdjoinedAnnuli.exists_union G (fun i ↦ J.mapAnnulus (A.annulus i)) c
    (fun i j ne ↦ by
      change Disjoint (J.mapAnnulus _).support (J.mapAnnulus _).support
      rw [image,image]
      exact disjoint_image_of_injective inj (A.pairwise_disjoint ne))
    (fun i ↦ by rw [image,← tr.image_support]; exact disjoint_image_of_injective inj (A.disjoint_graph i))
    (fun i x hx ↦ by
      obtain ⟨p,hp,rfl⟩ := image i ▸ hx
      have b := middle p (.inr (mem_iUnion.mpr ⟨i,hp⟩))
      rw [endpoint]
      change 0 < k*(p.2.2+0*p.1)+1/2 ∧ k*(p.2.2+0*p.1)+1/2 < 1
      simp only [zero_mul,add_zero]
      exact ⟨by linarith [b.1],by linarith [b.2]⟩)
  exact ⟨⟨G,tr,H,parts,fun i ↦ (charts i).1,fun i ↦ (charts i).2⟩⟩

end SurgeryPair.FramedAnnuli

/-- All colored unions, on both sides, can use the same positive affine height
map. The entire cylinder fits between the new collar planes. In particular
the exterior coincidences of every old chart hold in one slab coordinate system. -/
theorem FennRourkeInsertion.exists_positionedUnions (h : FennRourkeInsertion P Q) :
    ∃ (k : ℝ) (hk : 0 < k) (A : P.FramedAnnuli) (B : Q.FramedAnnuli) (ε : Fin m → ℝ),
      (∀ x ∈ h.cylinder.window, k*x.2.2+1/2 ∈ Ioo (1/4 : ℝ) (3/4)) ∧
      (B.annulus (h.components 0)).support ⊆ interior h.cylinder.window ∧
      (∀ i, 0 < ε i ∧
        (∀ u ∈ unitSquare, h.cylinder.replaces ((A.annulus i).param u) ((B.annulus (h.components i.succ)).param u)) ∧
        ∀ t, P.link.curve i t ∈ h.cylinder.window → ∀ y : ℝ,
          (A.annulus i).param (t/(2*π),y) = P.link.curve i t + (ε i*(y-1/2)) •
            (-(deriv (P.link.plane i) t).im / ‖deriv (P.link.plane i) t‖,0,
              (deriv (P.link.plane i) t).re / ‖deriv (P.link.plane i) t‖)) ∧
      (∀ c, Nonempty (A.PositionedUnion (SpaceIsotopy.verticalAffine hk (1/2) 0) c)) ∧
      ∀ c, Nonempty (B.PositionedUnion (SpaceIsotopy.verticalAffine hk (1/2) 0) c) := by
  obtain ⟨A,B,ε,mer,data⟩ := h.exists_framedAnnuli_replacing
  let S : Set ℝ := (fun p : Space ↦ p.2.2) '' (A.carrier ∪ B.carrier) ∪ Icc h.cylinder.bottom h.cylinder.top
  have comp : IsCompact S := ((A.compact_carrier.union B.compact_carrier).image continuous_snd.snd).union isCompact_Icc
  obtain ⟨M,hM,bound⟩ := comp.isBounded.exists_pos_norm_le
  let k := 1/(4*(M+1))
  have hk : 0 < k := by dsimp [k]; positivity
  have middle (z : ℝ) (hz : z ∈ S) : k*z+1/2 ∈ Ioo (1/4 : ℝ) (3/4) := by
    have hb := abs_le.mp (bound z hz)
    dsimp only [k,mem_Ioo]
    constructor <;> field_simp <;> linarith
  refine ⟨k,hk,A,B,ε,fun _ hx ↦ middle _ (.inr hx.2),mer,data,?_,?_⟩
  · exact A.nonempty_positionedUnion hk (fun p hp ↦ middle _ (.inl ⟨p,.inl hp,rfl⟩))
  · exact B.nonempty_positionedUnion hk (fun p hp ↦ middle _ (.inl ⟨p,.inr hp,rfl⟩))

end Turaev94.KirbyCalculus
