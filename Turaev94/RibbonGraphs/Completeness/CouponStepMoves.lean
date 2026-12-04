/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BeltBundleMoves
public import Turaev94.RibbonGraphs.Completeness.CouponSlideWords
public import Turaev94.RibbonGraphs.Completeness.CouponStepLocalization
public import Turaev94.RibbonGraphs.Completeness.CouponStepReduction
import Turaev94.RibbonGraphs.Completeness.ElementaryWords
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Word comparison after localizing coupon motion

A certificate for the localized part consists of actual ranked slices joined by
coupon slides, integral belt moves, strand zigzags and exchanges of disjoint levels. A further
motion fixing the material coupons can put the pulled-back target into sliced
position. Given these geometric data, the sole word comparison is on an
ambient movie fixing all coupon germs, with identical matched endpoint frames.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter RibbonWord
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- A complete slicing together with its actual geometric representative. -/
structure SlicedSurface (s t : List (SignedColor C)) where
  surface : ColoredRibbonSurface C s t
  projection : StandardProjection surface
  slicing : projection.SlicedProjection

/-- One recognized change of the ranked features of two full geometric slicings. -/
inductive CouponRankMove (A B : SlicedSurface s t) : Prop
  | same (h : A.slicing.slices.rankedFeatures = B.slicing.slices.rankedFeatures)
  | exchange (k n : ℕ) (f g : WordWithBoundary C) (before after : List (ℕ × WordWithBoundary C))
      (hs : A.slicing.slices.rankedFeatures = before ++ (k,f) :: (k+f.2.1.length+n,g) :: after)
      (ht : B.slicing.slices.rankedFeatures = before ++ (k+f.1.length+n,g) :: (k,f) :: after)
  | zigzag (V : C) (upward : Bool) (l r : List (SignedColor C))
      (before after : List (ℕ × WordWithBoundary C))
      (cut : A.slicing.slices.boundaryAfter before.length =
        (l ++ [if upward then SignedColor.up V else SignedColor.down V]) ++ r)
      (hs : A.slicing.slices.rankedFeatures = before ++
        [(l.length + (if upward then 1 else 0), ⟨_,_,cup V⟩),
         (l.length + (if upward then 0 else 1), ⟨_,_,cap V⟩)] ++ after)
      (ht : B.slicing.slices.rankedFeatures = before ++ after)
  | slide {u v : List (SignedColor C)} (σ : CrossingSign) (a : SignedColor C)
      (f : boundaryObject u ⟶ boundaryObject v) (l r : List (SignedColor C))
      (before after : List (ℕ × WordWithBoundary C))
      (cut : A.slicing.slices.boundaryAfter before.length = (l ++ (a :: u)) ++ r)
      (hs : A.slicing.slices.rankedFeatures = before ++ (blockCrossings σ a l.length u ++
        [(l.length,⟨u,v,ofGenerator (.coupon f)⟩)]) ++ after)
      (ht : B.slicing.slices.rankedFeatures = before ++ ((l.length+1,⟨u,v,ofGenerator (.coupon f)⟩) ::
        blockCrossings σ a l.length v) ++ after)
  | belt {u v : List (SignedColor C)} (n : ℤ) (f : boundaryObject u ⟶ boundaryObject v)
      {ranks : List (ℕ × WordWithBoundary C)} (model : ElementaryCoupon.IsBeltReading n f ranks)
      (l r : List (SignedColor C)) (before after : List (ℕ × WordWithBoundary C))
      (cut : A.slicing.slices.boundaryAfter before.length = (l ++ u) ++ r)
      (hs : A.slicing.slices.rankedFeatures = before ++ ranks.map (fun p ↦ (l.length+p.1,p.2)) ++ after)
      (ht : B.slicing.slices.rankedFeatures = before ++ ((ElementaryCoupon.slicing f).slices.rankedFeatures.map
        (fun p ↦ (l.length+p.1,p.2))) ++ after)

/-- A finite sequence of recognized moves can run in either direction. -/
theorem wordEquiv_of_coupon_rank_moves {A B : SlicedSurface s t}
    (moves : Relation.EqvGen CouponRankMove A B) :
    WordEquiv true A.slicing.readWord B.slicing.readWord := by
  induction moves with
  | rel X Y h =>
    cases h with
    | same h =>
      change WordEquiv true X.slicing.slices.readWord Y.slicing.slices.readWord
      rw [X.slicing.slices.readWord_eq_of_rankedFeatures_eq Y.slicing.slices h]
      exact .refl _
    | exchange k n f g lo hi hs ht =>
      exact X.slicing.slices.wordEquiv_of_exchange_levels Y.slicing.slices
        true k n f g lo hi hs ht
    | zigzag V upward l r lo hi cut hs ht =>
      exact X.slicing.slices.wordEquiv_of_zigzag Y.slicing.slices true V upward l r lo hi cut hs ht
    | slide σ a f l r lo hi cut hs ht =>
      exact X.slicing.slices.wordEquiv_of_coupon_slide Y.slicing.slices
        σ a f l r lo hi cut hs ht
    | belt n f model l r lo hi cut hs ht =>
      exact X.slicing.slices.wordEquiv_of_integral_belt Y.slicing.slices
        n f model l r lo hi cut hs ht
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Geometric and combinatorial data for the localized correction. A redraw
of the pulled-back surface fixes its marked coupons throughout and connects
to the original target through recognized ranked moves. -/
def AdmitsCouponNormalization (K : ColoredRibbonSurface C s t) (B : SlicedSurface s t) : Prop :=
  ∃ (A : SlicedSurface s t) (J : AmbientIsotopy), Nonempty (ColoredMatching J K A.surface) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ q p, p ∈ (K.surface.coupon q).support → J.timeMap t =ᶠ[𝓝 p] id) ∧
    Relation.EqvGen CouponRankMove A B

/-- The word hypothesis for the fixed-coupon piece, allowing a new
parametrization and permutation of the target components. -/
def FixedCouponComparison (A : SlicedSurface s t) : Prop :=
  ∀ (B : SlicedSurface s t) (I : AmbientIsotopy) (m : ColoredMatching I A.surface B.surface),
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ q p, p ∈ (A.surface.surface.coupon q).support →
      I.timeMap t =ᶠ[𝓝 p] id) →
    (∀ q, A.projection.frame q = B.projection.frame (m.coupons q)) →
    WordEquiv true A.slicing.readWord B.slicing.readWord

/-- Equal realizations yield a fixed-coupon movie and a localized correction
in any neighborhood of the coupon tracks. If that correction admits a ranked
normalization, fixed-coupon comparison on the residual movie suffices. -/
theorem exists_localized_coupon_reduction (A B : SlicedSurface s t)
    (eq : A.slicing.realization = B.slicing.realization) :
    ∃ (I : AmbientIsotopy) (m : ColoredMatching I A.surface B.surface), ∀ U : Set Space, IsOpen U →
      I.track (⋃ q, (A.surface.surface.coupon q).support) ⊆ U →
      ∃ (L R : AmbientIsotopy) (hc : L.symm.FixesCollars)
        (mr : ColoredMatching R A.surface (B.surface.moved L.symm hc)),
        mr.coupons = m.coupons ∧ (∀ t p, p ∉ U → L.timeMap t p = p) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ slab,
          L.timeMap t (R.timeMap t p) = I.timeMap (Real.smoothTransition t) p) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ q p, p ∈ (A.surface.surface.coupon q).support → R.timeMap t =ᶠ[𝓝 p] id) ∧
        (AdmitsCouponNormalization (B.surface.moved L.symm hc) B → FixedCouponComparison A →
          WordEquiv true A.slicing.readWord B.slicing.readWord) := by
  obtain ⟨I,⟨m⟩⟩ := (A.surface.isotopyClass_eq_iff B.surface).mp eq
  refine ⟨I,m,?_⟩
  intro U op track
  obtain ⟨L,R,hc,mr,idx,out,split,fix,forms⟩ := m.exists_fixed_coupon_movie A.projection op track
  refine ⟨L,R,hc,mr,idx,out,split,fix,?_⟩
  rintro ⟨Z,J,⟨mj⟩,jfix,moves⟩ compare
  let matched := mr.trans mj
  have fixed (t : ℝ) (ht : t ∈ Icc 0 1) q p (hp : p ∈ (A.surface.surface.coupon q).support) :
      (R.trans J).timeMap t =ᶠ[𝓝 p] id := by
    have mem := (A.projection.flat q).1 ▸ hp
    have hq : p ∈ ((B.surface.moved L.symm hc).surface.coupon (m.coupons q)).support := by
      rw [(forms q).1.1]
      exact mem
    exact ((fix t ht q p hp).fun_comp (J.timeMap t)).trans (jfix t ht _ p hq)
  apply (compare Z (R.trans J) matched fixed ?_).trans (wordEquiv_of_coupon_rank_moves moves)
  intro q
  have fr := matched.coupon_frame_of_fixed_germ q (A.projection.flat q) (A.projection.coupon_blackboard q)
    (fixed 1 ⟨zero_le_one,le_rfl⟩ q)
  exact fr.1.eq (Z.projection.flat _)

end Turaev94.RibbonGraphs.StandardProjection
