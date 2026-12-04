/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsRepresentative
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Turaev94.RibbonGraphs.StandardPosition.CouponContraction

/-!
# Removing projected core contacts with coupons

Apply the inverse of the column contractions to the colored surface. At a
depth close to the coupon, contraction stays within its rectangle, where
smoothness of the seams excludes a second sheet. At all other surface depths
the contracted rectangle misses the original cores. The motion fixes ambient
neighborhoods of the coupons and of both slab boundaries.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory
open scoped Topology ContDiff

private theorem inverse_fixed_off {J : AmbientIsotopy} {K : Set Space}
    (fix : ∀ x ∉ K, J.endpoint x = x) {x : Space} (hx : x ∈ slab) (outside : x ∉ K) :
    J.symm.endpoint x = x := by
  simpa only [fix x outside] using J.leftInvOn_endpoint hx

/-- An endpoint supported on a compact subset of the open slab fixes a pair of collars. -/
theorem AmbientIsotopy.fixesCollars_of_eqOn_compl {J : AmbientIsotopy} {K : Set Space}
    (hk : IsCompact K) (inside : ∀ x ∈ K, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (fix : ∀ x ∈ slab, x ∉ K → J.endpoint x = x) : J.FixesCollars := by
  have small : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x ∈ K, d < x.2.2 ∧ x.2.2 < 1-d := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have h := inside x hx
    exact ((isOpen_lt continuous_fst continuous_snd.snd.snd).inter
      (isOpen_lt continuous_snd.snd.snd (continuous_const.sub continuous_fst))).mem_nhds
        (show (0 : ℝ) < x.2.2 ∧ x.2.2 < 1-0 by rw [sub_zero]; exact ⟨h.1,h.2⟩)
  obtain ⟨d,h,hd⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  exact ⟨d,hd,fun x hx hc ↦ fix x hx (fun hK ↦
    hc.elim (h x hK).1.not_ge (h x hK).2.not_ge)⟩

/-- Fixing a neighborhood of a flat coupon preserves both its frame and its chart orientation. -/
theorem RibbonSurface.coupon_moved_of_fixed_germ {k l : ℕ} (P : RibbonSurface k l)
    (I : AmbientIsotopy) (hI : I.FixesCollars) (i : Fin P.coupons) {F : CouponFrame}
    (flat : F.Realizes (P.coupon i)) (black : (P.coupon i).IsBlackboard)
    (fixed : ∀ x ∈ (P.coupon i).support, I.endpoint =ᶠ[𝓝 x] id) :
    F.Realizes ((P.moved I hI).coupon i) ∧ ((P.moved I hI).coupon i).IsBlackboard := by
  let Q := (P.coupon i).toSmoothPatch
  have same {A : Set Space} (sub : A ⊆ Q.support) : I.endpoint '' A = A :=
    (show EqOn I.endpoint id A from fun x hx ↦ (fixed x (sub hx)).self_of_nhds).image_eq.trans (image_id A)
  have hs := P.coupon_support_subset_slab i
  refine ⟨⟨(Q.moved_support I hs).trans ((same Subset.rfl).trans flat.1),fun e ↦
    (Q.moved_base I hs e).trans ((same (Q.base_subset_support e)).trans (flat.2 e))⟩,?_⟩
  intro p hp
  have germ : I.endpoint ∘ Q.param =ᶠ[𝓝 p] Q.param :=
    (fixed _ (mem_image_of_mem _ hp)).comp_tendsto Q.smooth.continuous.continuousAt
  change 0 < pictureArea (picture (fderiv ℝ (I.endpoint ∘ Q.param) p (1,0)))
    (picture (fderiv ℝ (I.endpoint ∘ Q.param) p (0,1)))
  rw [germ.fderiv_eq]
  exact black p hp

namespace ColoredRibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

private theorem exists_isotopy_clearing_frames (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (sep : Pairwise fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top)) :
    ∃ (I : AmbientIsotopy) (hI : I.FixesCollars),
      (∀ i x, x ∈ (G.surface.coupon i).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      ∀ (p : (G.moved I hI).surface.CorePoint) i,
        (G.moved I hI).surface.location p ∈ (F i).rectangle →
          (G.moved I hI).surface.depthCoord p = (F i).depth := by
  classical
  let P := G.surface
  choose O b _ safe smooth bounds compact supp one using CouponFrame.exists_contact_cutoff flat sep
  choose c hc away using fun i ↦ P.exists_nhds_disjoint_projectedCores (F i)
  let depths := (fun x : Space ↦ x.2.1) '' P.support
  obtain ⟨J,depth,fix,contract⟩ := CouponFrame.exists_column_contraction F c hc _ away
    (fun i ↦ depths ∩ (O i)ᶜ) b smooth bounds compact
    (fun i x hx ↦ ⟨(supp i x hx).1,(supp i x hx).2.2⟩) (fun i x hx h ↦ one i x hx h.1 h.2)
  let K := ⋃ i, tsupport (b i)
  have hK : IsCompact K := isCompact_iUnion compact
  have stationary (x : Space) (hx : x ∉ K) : J.endpoint x = x := fix x (fun i hi ↦ hx (mem_iUnion.mpr ⟨i,hi⟩))
  have hI := AmbientIsotopy.fixesCollars_of_eqOn_compl (J := J.symm) hK (fun x hx ↦ by
    obtain ⟨i,h⟩ := mem_iUnion.mp hx; exact (supp i x h).1) (fun _ hx ↦ inverse_fixed_off stationary hx)
  refine ⟨J.symm,hI,?_,?_⟩
  · intro q x hx
    have onQ := (flat q).1 ▸ hx
    have outside : x ∉ K := by
      rintro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      by_cases eq : q = i
      · subst i; exact (supp q x hi).2.1 onQ.2
      · exact (supp i x hi).2.2 q eq onQ.1.2
    have hin := P.coupon_interior q hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds outside,
      (isOpen_Ioo.preimage continuous_snd.snd).mem_nhds hin] with v hv hz
    exact inverse_fixed_off stationary ⟨hz.1.le,hz.2.le⟩ hv
  · intro p i hp
    let v := (P.movedCorePoints J.symm hI).symm p
    let x := P.coreCurve v.1 v.2.val
    let w := J.symm.endpoint x
    have he : (G.moved J.symm hI).surface.coreCurve p.1 p.2.val = w := by
      obtain ⟨a | a,u⟩ := p <;> rfl
    have hw : picture w ∈ (F i).rectangle := (congrArg picture he) ▸ hp
    have mem : x ∈ P.support := P.core_mem_support v
    have back : J.endpoint w = x := J.right_inv 1 ⟨zero_le_one,le_rfl⟩ x (P.in_slab x mem)
    have dy : w.2.1 = x.2.1 := (depth w).symm.trans (congrArg (fun y : Space ↦ y.2.1) back)
    obtain ⟨hrect,hfar⟩ := contract i w hw
    rw [back] at hrect hfar
    have hy : w.2.1 ∈ O i := by
      by_contra out
      exact hfar ⟨dy ▸ mem_image_of_mem _ mem,out⟩ v rfl
    have close := safe i _ (dy ▸ hy) _ hrect mem
    exact (congrArg (fun y : Space ↦ y.2.1) he).trans (dy.trans close)

/-- Every colored surface admits flat blackboard coupons in disjoint height
intervals whose only projected core contacts are the attached band ends. -/
theorem exists_flat_coupon_representative_with_contacts (G : ColoredRibbonSurface C s t) :
    ∃ (H : ColoredRibbonSurface C s t) (F : Fin H.surface.coupons → CouponFrame),
      H.isotopyClass = G.isotopyClass ∧ H.surface.coupons = G.surface.coupons ∧
      (∀ i, (F i).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      Pairwise (fun i j ↦ Disjoint (Icc (F i).bottom (F i).top) (Icc (F j).bottom (F j).top)) ∧
      ∀ p i, H.surface.location p ∈ (F i).rectangle ↔ H.surface.AttachedAt p i := by
  obtain ⟨P,F,eq,flat,_,sep⟩ := G.exists_flat_coupon_representative
  obtain ⟨I,hI,fixed,depth⟩ := exists_isotopy_clearing_frames P F (fun i ↦ (flat i).1) sep
  let H := P.moved I hI
  have forms (i) := P.surface.coupon_moved_of_fixed_germ I hI i (flat i).1 (flat i).2 (fixed i)
  have same := (P.moved_isotopyClass I hI).trans eq
  obtain ⟨_,⟨m⟩⟩ := (H.isotopyClass_eq_iff G).mp same
  refine ⟨H,F,same,by simpa only [Fintype.card_fin] using Fintype.card_congr m.coupons,forms,sep,?_⟩
  intro p i
  constructor
  · intro hit
    exact (CouponFrame.contacts_iff_of_depth (forms i).1 p (depth p i hit)).mp hit
  · intro attached
    obtain ⟨b | a,u⟩ := p
    · obtain ⟨e,side,j,hu,he⟩ := attached
      have base : H.surface.coreCurve (.inl b) u.val ∈ (H.surface.band b).base e :=
        ⟨1/2,by norm_num, by change _ = (H.surface.band b).param (1/2,u.val); rw [hu]⟩
      exact ((forms i).1.1 ▸ ((H.surface.band_coupon b i _).mpr ⟨e,side,j,he,base⟩).2).1
    · exact attached.elim

end ColoredRibbonSurface

end Turaev94.RibbonGraphs
