/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.MorseEvents
public import Turaev94.RibbonGraphs.StandardPosition.RelativePerturbation
import Turaev94.RibbonGraphs.StandardPosition.ShearParameters
import Turaev94.RibbonGraphs.StandardPosition.CrossingLocus
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Turaev94.RibbonGraphs.StandardPosition.MorsePerturbation

/-!
# Coupon-relative transversality and Morse core representatives

A quadratic horizontal shear in the cutoff depth preserves the height
functions exactly. The picture cutoff is one on the original double points
and near critical points. A second cutoff, one at all surface depths, makes
the ambient family compactly supported in the open slab.

First clean the coupon columns, then perturb the height, and finally separate
the level branches by a height-preserving shear. All crossing and extremum
properties refer to the very same colored representative.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.ColoredRibbonSurface

open Set Filter Function CategoryTheory
open scoped ContDiff Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- An immersed Morse core projection with only transverse double crossings
at regular heights, relative to the clean flat coupon frames and the collars.
Any full-width blackboard pieces remain blackboard. -/
theorem exists_relative_transverse_projection (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i)
    (simple : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0) :
    ∃ (I : AmbientIsotopy) (hI : I.FixesCollars), let H := G.moved I hI
      (∀ i, (F i).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      (∀ p i, H.surface.location p ∈ (F i).rectangle ↔ H.surface.AttachedAt p i) ∧
      (∀ b, (G.surface.band b).IsBlackboard → (H.surface.band b).IsBlackboard) ∧
      (∀ j, (G.surface.annulus j).IsBlackboard → (H.surface.annulus j).IsBlackboard) ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 →
        deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0) ∧
      (∀ p, H.surface.tangent p ≠ 0) ∧ ∀ p q, H.surface.Overcrossing p q →
        (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0 ∧
        pictureArea (H.surface.tangent p) (H.surface.tangent q) ≠ 0 ∧
        ∀ v, H.surface.location v = H.surface.location p → v = p ∨ v = q := by
  classical
  let P := G.surface
  obtain ⟨b,hb,cb,sub,oldCrit,oldDouble⟩ := P.exists_crossing_cutoff flat black contacts
  let depths := (fun x : Space ↦ x.2.1) '' P.support
  obtain ⟨d,hd,cd,_,one⟩ := exists_smooth_plateau (P.isCompact.image continuous_snd.fst)
    isOpen_univ (show depths ⊆ univ from subset_univ _)
  let Y (x : Space) := b (picture x) * d x.2.1 * x.2.1
  have pic : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  have sy : ContDiff ℝ ∞ Y := ((hb.comp pic).mul (hd.comp contDiff_snd.fst)).mul contDiff_snd.fst
  let lift (w : (ℝ × ℝ) × ℝ) : Space := (w.1.1,w.2,w.1.2)
  let K := lift '' (tsupport b ×ˢ tsupport d)
  have ck : IsCompact K := (cb.prod cd).image (continuous_fst.fst.prodMk
    (continuous_snd.prodMk continuous_fst.snd))
  let f (a : ℝ × ℝ) (x : Space) : Space := (DepthShear.abscissa a x.1 (Y x) x.2.2,x.2)
  have sm : ContDiff ℝ ∞ (uncurry f) := by
    let z (w : (ℝ × ℝ) × Space) := w.2.2.2
    have sz : ContDiff ℝ ∞ z := contDiff_snd.snd.snd
    have yy := sy.comp (contDiff_snd (E := ℝ × ℝ))
    exact (contDiff_snd.fst.add ((((sz.mul (contDiff_const.sub sz)).mul yy).mul
      (contDiff_fst.fst.add (contDiff_fst.snd.mul yy))))).prodMk contDiff_snd.snd
  have dz (p : P.CorePoint) : d =ᶠ[𝓝 (P.depthCoord p)] fun _ ↦ 1 :=
    one _ (mem_image_of_mem _ (P.core_mem_support p))
  have inner := P.critical_interior_avoids_frames flat black contacts
  have generic := P.ae_regular_localized_shear Y sy (P.finite_critical_of_nondegenerate simple)
    (fun p h ↦ (inner p h).1) (fun p h ↦ by
      filter_upwards [pic.continuous.continuousAt.eventually (oldCrit p h),
        continuous_snd.fst.continuousAt.eventually (dz p)] with x hx hy
      change b (picture x) * d x.2.1 * x.2.1 = x.2.1
      rw [hx,hy,one_mul,one_mul]) (fun p q ne eq ↦ by
      have hit := oldDouble p q ne eq
      have hs : P.location p ∈ tsupport b := subset_tsupport _ (show b (P.location p) ≠ 0 from hit ▸ one_ne_zero)
      refine ⟨(sub _ hs).1,?_⟩
      change b (P.location p) * d (P.depthCoord p) * P.depthCoord p ≠
        b (P.location q) * d (P.depthCoord q) * P.depthCoord q
      simpa only [← eq,hit,(dz p).self_of_nhds,(dz q).self_of_nhds,one_mul] using
        P.depthCoord_ne_of_location_eq ne eq)
  obtain ⟨a,I,hI,⟨regular,cross⟩,endpoint,forms,cont,bands,rings⟩ := G.exists_relative_perturbation
    F flat black contacts f sm (by funext x; simp [f,DepthShear.abscissa]) ck
    (by rintro _ ⟨⟨u,y⟩,⟨hu,_⟩,rfl⟩; exact sub u hu) (fun a x hx ↦ by
      have outside : picture x ∉ tsupport b ∨ x.2.1 ∉ tsupport d := by
        by_contra! both
        exact hx ⟨(picture x,x.2.1),both,rfl⟩
      have zero : Y x = 0 := by
        rcases outside with h | h
        · simp [Y,image_eq_zero_of_notMem_tsupport h]
        · simp [Y,image_eq_zero_of_notMem_tsupport h]
      simp [f,DepthShear.abscissa,zero]) generic
  let H := G.moved I hI
  let e := P.movedCorePoints I hI
  let c (r : P.Strand) u := let x := P.coreCurve r u; (x.1,Y x,x.2.2)
  have proj (p : P.CorePoint) : H.surface.projectedCore (e p).1 = DepthShear.project a (c p.1) := by
    funext u
    have he : H.surface.coreCurve (e p).1 u = I.endpoint (P.coreCurve p.1 u) := by
      obtain ⟨j | j,v⟩ := p <;> rfl
    change picture (H.surface.coreCurve (e p).1 u) = _
    rw [he,endpoint,DepthShear.project_apply]
    rfl
  have arg (p : P.CorePoint) : (e p).2.val = p.2.val := by obtain ⟨j | j,v⟩ := p <;> rfl
  have height (p : P.CorePoint) : H.surface.heightFunction (e p).1 = P.heightFunction p.1 := by
    funext u
    change (H.surface.projectedCore (e p).1 u).2 = _
    rw [proj,DepthShear.project_apply]
    rfl
  have ht (p : P.CorePoint) : (H.surface.tangent (e p)).2 = (P.tangent p).2 := by
    exact (H.surface.deriv_heightFunction (e p)).symm.trans
      ((congrArg₂ (fun f u ↦ deriv f u) (height p) (arg p)).trans (P.deriv_heightFunction p))
  have vel (p : P.CorePoint) : H.surface.tangent (e p) = deriv (DepthShear.project a (c p.1)) p.2.val := by
    change deriv (H.surface.projectedCore (e p).1) _ = _
    rw [proj,arg]
  have loc (p : P.CorePoint) : H.surface.location (e p) = DepthShear.project a (c p.1) p.2.val := by
    change H.surface.projectedCore (e p).1 _ = _
    rw [proj,arg]
  refine ⟨I,hI,forms,cont,bands,rings,?_,?_,?_⟩
  · intro v hv
    obtain ⟨p,rfl⟩ := e.surjective v
    change deriv (deriv (H.surface.heightFunction (e p).1)) _ ≠ 0
    rw [height,arg]
    exact simple p ((ht p).symm.trans hv)
  · intro v
    obtain ⟨p,rfl⟩ := e.surjective v
    exact vel p ▸ regular p
  · intro v w over
    obtain ⟨p,rfl⟩ := e.surjective v
    obtain ⟨q,rfl⟩ := e.surjective w
    have ne : p ≠ q := fun eq ↦ over.2.ne (congrArg (fun j ↦ H.surface.depthCoord (e j)) eq)
    obtain ⟨hp,hq,area,two⟩ := cross p q ne ((loc p).symm.trans (over.1.trans (loc q)))
    refine ⟨ht p ▸ hp,ht q ▸ hq,?_,?_⟩
    · change pictureArea (H.surface.tangent (e p)) (H.surface.tangent (e q)) ≠ 0
      rw [vel,vel]
      exact area
    · intro v hv
      obtain ⟨u,rfl⟩ := e.surjective v
      exact (two u ((loc u).symm.trans (hv.trans (loc p)))).imp (congrArg e) (congrArg e)

end Turaev94.RibbonGraphs.ColoredRibbonSurface

namespace Turaev94.RibbonGraphs.ColoredRibbonSurface

open CategoryTheory Set StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Starting at clean flat coupons, the two small perturbations keep every
full-width piece which is already blackboard. -/
theorem exists_morse_core_representative_of_contacts (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i) :
    ∃ (H : ColoredRibbonSurface C s t) (e : Fin G.surface.coupons ≃ Fin H.surface.coupons),
      H.isotopyClass = G.isotopyClass ∧
      (∀ i, (F (e.symm i)).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      (∀ p i, H.surface.location p ∈ (F (e.symm i)).rectangle ↔ H.surface.AttachedAt p i) ∧
      ((∀ b, (G.surface.band b).IsBlackboard) → ∀ b, (H.surface.band b).IsBlackboard) ∧
      ((∀ j, (G.surface.annulus j).IsBlackboard) → ∀ j, (H.surface.annulus j).IsBlackboard) ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 →
        deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0) ∧
      (∀ p, H.surface.tangent p ≠ 0) ∧ ∀ p q, H.surface.Overcrossing p q →
        (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0 ∧
        pictureArea (H.surface.tangent p) (H.surface.tangent q) ≠ 0 ∧
        ∀ v, H.surface.location v = H.surface.location p → v = p ∨ v = q := by
  obtain ⟨I,hi,fr,hit,bands,rings,simple⟩ := G.exists_relative_morse_height F flat black contacts
  let P := G.moved I hi
  obtain ⟨J,hj,forms,cont,bands',rings',morse,reg,cross⟩ := P.exists_relative_transverse_projection
    F (fun i ↦ (fr i).1) (fun i ↦ (fr i).2) hit simple
  exact ⟨P.moved J hj,Equiv.refl _,(P.moved_isotopyClass J hj).trans (G.moved_isotopyClass I hi),
    forms,cont,fun h b ↦ bands' b (bands b (h b)),fun h j ↦ rings' j (rings j (h j)),morse,reg,cross⟩

/-- Every colored ribbon surface has an isotopic representative with clean
flat coupons, immersed Morse cores, and only transverse height-regular double
crossings. This construction also preserves the number of coupons. -/
theorem exists_morse_core_representative (G : ColoredRibbonSurface C s t) :
    ∃ (H : ColoredRibbonSurface C s t) (F : Fin H.surface.coupons → CouponFrame),
      H.isotopyClass = G.isotopyClass ∧ H.surface.coupons = G.surface.coupons ∧
      (∀ i, (F i).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      Pairwise (fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top)) ∧
      (∀ p i, H.surface.location p ∈ (F i).rectangle ↔ H.surface.AttachedAt p i) ∧
      (∀ p, H.surface.tangent p ≠ 0) ∧
      (∀ p q, p ≠ q → H.surface.location p = H.surface.location q →
        H.surface.depthCoord p ≠ H.surface.depthCoord q) ∧
      (∀ p q, H.surface.Overcrossing p q → H.surface.InteriorParameter p ∧ H.surface.InteriorParameter q ∧
        (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0 ∧
        pictureArea (H.surface.tangent p) (H.surface.tangent q) ≠ 0 ∧
        ∀ v, H.surface.location v = H.surface.location p → v = p ∨ v = q) ∧
      {p : H.surface.CorePoint | (H.surface.tangent p).2 = 0}.Finite ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 → (Event.minimum p).Occurs ∨ (Event.maximum p).Occurs) ∧
      (∀ p : H.surface.CorePoint, (Event.minimum p).Occurs → 0 < deriv (deriv (H.surface.heightFunction p.1)) p.2.val) ∧
      (∀ p : H.surface.CorePoint, (Event.maximum p).Occurs → deriv (deriv (H.surface.heightFunction p.1)) p.2.val < 0) := by
  obtain ⟨P,F,hP,count,forms,sep,cont⟩ := G.exists_flat_coupon_representative_with_contacts
  obtain ⟨H,e,hH,fr,hit,_,_,morse,reg,cross⟩ := P.exists_morse_core_representative_of_contacts F
    (fun i ↦ (forms i).1) (fun i ↦ (forms i).2) cont
  let E i := F (e.symm i)
  have flat (i) : (E i).Realizes (H.surface.coupon i) := (fr i).1
  have inner := H.surface.critical_interior_avoids_frames flat (fun i ↦ (fr i).2) hit
  have card : P.surface.coupons = H.surface.coupons := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  refine ⟨H,E,hH.trans hP,card.symm.trans count,fr,fun i j ne ↦ sep (e.symm.injective.ne ne),hit,reg,
    fun _ _ ↦ H.surface.depthCoord_ne_of_location_eq,?_,H.surface.finite_critical_of_nondegenerate morse,
    H.morse_events_of_nondegenerate (fun p h ↦ (inner p h).1) morse⟩
  intro p q over
  have hi := H.surface.interior_of_overcrossing E flat hit over
  exact ⟨hi.1,hi.2,cross p q over⟩

end Turaev94.RibbonGraphs.ColoredRibbonSurface
