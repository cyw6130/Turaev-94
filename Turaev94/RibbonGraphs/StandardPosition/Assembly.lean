/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CoreRepresentative
public import Turaev94.RibbonGraphs.StandardPosition.PositiveCoreFraming
import Turaev94.RibbonGraphs.StandardPosition.CurlFraming

/-!
# Morse standard projections of colored ribbon surfaces

Prepare the coupon columns and immersed cores, concentrate each framing
winding on an isolated vertical arc, and exchange it for curls. Ambient
thinning gives blackboard charts across their full widths. Relative Morse
and crossing perturbations then give the hypotheses of horizontal slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ColoredRibbonSurface

open CategoryTheory Set StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- A blackboard surface with clean flat coupons admits a Morse standard
projection in the same isotopy class. The coupon intervals retain their
pairwise separation. -/
theorem exists_morse_standardProjection_of_blackboard (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (sep : Pairwise fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top))
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i)
    (bands : ∀ b, (G.surface.band b).IsBlackboard) (rings : ∀ j, (G.surface.annulus j).IsBlackboard) :
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H),
      H.isotopyClass = G.isotopyClass ∧ H.surface.coupons = G.surface.coupons ∧
      Pairwise (fun i j ↦ Disjoint (Icc (D.frame i).bottom (D.frame i).top)
        (Icc (D.frame j).bottom (D.frame j).top)) ∧
      (∀ p q, H.surface.Overcrossing p q → (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0) ∧
      {p : H.surface.CorePoint | (H.surface.tangent p).2 = 0}.Finite ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 → (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs) ∧
      (∀ p : H.surface.CorePoint, (Event.minimum p).Occurs → 0 < deriv (deriv (H.surface.heightFunction p.1)) p.2.val) ∧
      (∀ p : H.surface.CorePoint, (Event.maximum p).Occurs → deriv (deriv (H.surface.heightFunction p.1)) p.2.val < 0) := by
  obtain ⟨H,e,eq,forms,hit,band,ring,morse,reg,cross⟩ :=
    G.exists_morse_core_representative_of_contacts F flat black contacts
  let E i := F (e.symm i)
  have frame (i) : (E i).Realizes (H.surface.coupon i) := (forms i).1
  have heights : Pairwise (fun i j ↦ Disjoint (Icc (E i).bottom (E i).top) (Icc (E j).bottom (E j).top)) :=
    fun i j ne ↦ sep (e.symm.injective.ne ne)
  let D : StandardProjection H := {
    frame := E
    flat := frame
    disjoint_frames := fun _ _ ne ↦ disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp (heights ne) hi.2 hj.2
    band_blackboard := band bands
    annulus_blackboard := ring rings
    coupon_blackboard i := (forms i).2
    regular := reg
    separated_depth := fun _ _ ↦ H.surface.depthCoord_ne_of_location_eq
    double_points := fun p q r h ↦ (cross p q h).2.2.2 r
    transverse := fun p q h ↦ (cross p q h).2.2.1
    interior_crossings := fun _ _ ↦ H.surface.interior_of_overcrossing E frame hit
    coupon_contacts := hit }
  have inner := H.surface.critical_interior_avoids_frames frame D.coupon_blackboard hit
  exact ⟨H,D,eq,by simpa only [Fintype.card_fin] using Fintype.card_congr e.symm,heights,
    fun p q h ↦ ⟨(cross p q h).1,(cross p q h).2.1⟩,H.surface.finite_critical_of_nondegenerate morse,
    H.morse_events_of_nondegenerate (fun p h ↦ (inner p h).1) morse⟩

/-- Positive picture Jacobian along the core of each band and annulus suffices
to obtain a full-width Morse standard projection by ambient thinning. -/
theorem exists_morse_standardProjection_of_positive_cores (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (sep : Pairwise fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top))
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i)
    (bands : ∀ b u, u ∈ Icc (0 : ℝ) 1 → 0 < projectedJacobian (G.surface.band b).param (1/2,u))
    (rings : ∀ j u, u ∈ Icc (0 : ℝ) 1 → 0 < projectedJacobian (G.surface.annulus j).param (u,1/2)) :
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H),
      H.isotopyClass = G.isotopyClass ∧ H.surface.coupons = G.surface.coupons ∧
      Pairwise (fun i j ↦ Disjoint (Icc (D.frame i).bottom (D.frame i).top)
        (Icc (D.frame j).bottom (D.frame j).top)) ∧
      (∀ p q, H.surface.Overcrossing p q → (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0) ∧
      {p : H.surface.CorePoint | (H.surface.tangent p).2 = 0}.Finite ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 → (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs) ∧
      (∀ p : H.surface.CorePoint, (Event.minimum p).Occurs → 0 < deriv (deriv (H.surface.heightFunction p.1)) p.2.val) ∧
      (∀ p : H.surface.CorePoint, (Event.maximum p).Occurs → deriv (deriv (H.surface.heightFunction p.1)) p.2.val < 0) := by
  obtain ⟨I,hi,fixed,core,band,ring⟩ := G.surface.exists_blackboard_of_positive_cores black bands rings
  let K := G.moved I hi
  have forms i := G.surface.coupon_moved_of_fixed_germ I hi i (flat i) (black i) (fixed i)
  have hit (p : K.surface.CorePoint) (i) :
      K.surface.location p ∈ (F i).rectangle ↔ K.surface.AttachedAt p i := by
    rcases p with ⟨b|j,u⟩
    · have eq := congrArg picture (core (.inl b) u.val u.property)
      exact (Iff.of_eq (congrArg (· ∈ (F i).rectangle) eq)).trans (contacts ⟨.inl b,u⟩ i)
    · have eq := congrArg picture (core (.inr j) u.val ⟨u.property.1,u.property.2.le⟩)
      exact (Iff.of_eq (congrArg (· ∈ (F i).rectangle) eq)).trans (contacts ⟨.inr j,u⟩ i)
  obtain ⟨H,D,h,c,rest⟩ := K.exists_morse_standardProjection_of_blackboard F
    (fun i ↦ (forms i).1) (fun i ↦ (forms i).2) sep hit band ring
  exact ⟨H,D,h.trans (G.moved_isotopyClass I hi),c,rest⟩

/-- Every colored ribbon surface admits an isotopic Morse standard projection.
The coupon count is preserved, so the construction preserves coupon-freeness.
The pointwise Morse condition is the input of horizontal slicing. The signed
extremum predicates and finite critical set refer to this same diagram. -/
theorem exists_morse_standardProjection (G : ColoredRibbonSurface C s t) :
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H),
      H.isotopyClass = G.isotopyClass ∧ H.surface.coupons = G.surface.coupons ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 → H.surface.InteriorParameter p ∧
        deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0) ∧
      Pairwise (fun i j ↦ Disjoint (Icc (D.frame i).bottom (D.frame i).top)
        (Icc (D.frame j).bottom (D.frame j).top)) ∧
      (∀ p q, H.surface.Overcrossing p q → (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0) ∧
      {p : H.surface.CorePoint | (H.surface.tangent p).2 = 0}.Finite ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 → (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs) ∧
      (∀ p : H.surface.CorePoint, (Event.minimum p).Occurs → 0 < deriv (deriv (H.surface.heightFunction p.1)) p.2.val) ∧
      (∀ p : H.surface.CorePoint, (Event.maximum p).Occurs → deriv (deriv (H.surface.heightFunction p.1)) p.2.val < 0) := by
  obtain ⟨P,F,classP,countP,flat,sep,hit,reg,_,cross,finite,_⟩ := G.exists_morse_core_representative
  obtain ⟨J,hJ,forms,hits,imm,u,sites⟩ := P.surface.exists_vertical_sites F (fun i ↦ (flat i).1)
    (fun i ↦ (flat i).2) hit reg finite (fun p q h ↦ (cross p q h).2.2.2.2.1)
  let V := P.moved J hJ
  obtain ⟨K,e,classK,frames,contacts,pos⟩ := V.exists_positive_framing_of_vertical_sites F
    (fun i ↦ (forms i).1) (fun i ↦ (forms i).2) hits imm u sites
  let E i := F (e.symm i)
  obtain ⟨H,D,classH,countH,dis,regular,crit,extrema,minima,maxima⟩ :=
    K.exists_morse_standardProjection_of_positive_cores E (fun i ↦ (frames i).1) (fun i ↦ (frames i).2)
      (fun _ _ ne ↦ sep (e.symm.injective.ne ne)) contacts (fun b ↦ pos (.inl b)) (fun j ↦ pos (.inr j))
  have count : K.surface.coupons = V.surface.coupons := by simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  exact ⟨H,D,classH.trans (classK.trans ((P.moved_isotopyClass J hJ).trans classP)),
    countH.trans (count.trans countP),H.interior_nondegenerate_of_morse_events extrema minima maxima,
    dis,regular,crit,extrema,minima,maxima⟩

end Turaev94.RibbonGraphs.ColoredRibbonSurface
