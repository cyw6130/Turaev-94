/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponStepFrames
public import Turaev94.RibbonGraphs.Completeness.FramingTwistReading
public import Turaev94.RibbonGraphs.Completeness.FramingTwistSmall
import Turaev94.RibbonGraphs.Completeness.WordCategory
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Short-step reduction on a fixed-coupon movie

At a sample, thinning can change the width of the ribbon. The sliced
representative records its unchanged space cores and all the specified frames.
On a movie with dense such samples and positive central Jacobians, it suffices
to compare nearby pairs in this class for any prescribed material tolerance.
The short-step comparison has no obligations at unsliced intermediate times.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- A sliced representative obtained by changing a material surface while
retaining its full space cores and the prescribed coupon frames. -/
structure FixedCoreSample (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) where
  motion : AmbientIsotopy
  collars : motion.FixesCollars
  projection : StandardProjection (G.moved motion collars)
  slicing : projection.SlicedProjection
  frames_eq : projection.frame = F
  cores_eq : ∀ i u, G.surface.AdmissibleParameter i u →
    (G.moved motion collars).surface.coreCurve i u = G.surface.coreCurve i u

/-- Construct the sample directly from the positive-width and genericity
conditions of a material core, with its marked flat coupons. -/
theorem FixedCoreSample.nonempty_of_positive_core_framing {G : ColoredRibbonSurface C s t}
    (F : Fin G.surface.coupons → CouponFrame)
    (flat : ∀ q, (F q).Realizes (G.surface.coupon q))
    (black : ∀ q, (G.surface.coupon q).IsBlackboard)
    (frames : Pairwise fun i j ↦ Disjoint (F i).rectangle (F j).rectangle)
    (contacts : ∀ p q, G.surface.location p ∈ (F q).rectangle ↔ G.surface.AttachedAt p q)
    (width : ∀ i u, u ∈ Icc (0 : ℝ) 1 →
      0 < projectedJacobian (G.surface.strandPatch i).param (G.surface.strandCenter i u))
    (regular : ∀ p, G.surface.tangent p ≠ 0)
    (cross : ∀ p q, G.surface.Overcrossing p q →
      pictureArea (G.surface.tangent p) (G.surface.tangent q) ≠ 0 ∧
      ∀ r, G.surface.location r = G.surface.location p → r = p ∨ r = q)
    (morse : ∀ p, (G.surface.tangent p).2 = 0 → G.surface.InteriorParameter p ∧
      deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0)
    (isolated : ∀ e f : StandardProjection.Event G, e.Occurs → f.Occurs → e ≠ f →
      e.baseHeight F .top < f.baseHeight F .bottom ∨ f.baseHeight F .top < e.baseHeight F .bottom) :
    Nonempty (FixedCoreSample G F) := by
  obtain ⟨I,hi,D,d,fr,cores,_⟩ := StandardProjection.exists_slicing_of_positive_core_framing
    F flat black frames contacts width regular cross morse isolated
  exact ⟨⟨I,hi,D,d,fr,cores⟩⟩

/-- A sample at an already sliced material surface reads its original word. -/
theorem FixedCoreSample.readWord_eq {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
    (d : D.SlicedProjection) (a : FixedCoreSample G D.frame) : a.slicing.readWord = d.readWord :=
  (d.readWord_eq_of_fixed_cores a.motion a.collars a.slicing a.frames_eq a.cores_eq).symm

private theorem compare_dense_samples {X : unitInterval → Type*}
    (W : ∀ u, X u → RibbonWord s t) (good : Dense {u | Nonempty (X u)})
    {δ : ℝ} (hδ : 0 < δ)
    (short : ∀ a b, a ≤ b → dist a b < δ → ∀ p q, WordEquiv true (W a p) (W b q))
    (p : X 0) (q : X 1) : WordEquiv true (W 0 p) (W 1 q) := by
  classical
  have both (a b : unitInterval) (h : dist a b < δ) (v : X a) (w : X b) :
      WordEquiv true (W a v) (W b w) := by
    rcases le_total a b with ab | ba
    · exact short a b ab h v w
    · exact (short b a ba (dist_comm a b ▸ h) w v).symm
  have pick (u : unitInterval) : ∃ v, dist v u < δ/4 ∧ Nonempty (X v) :=
    Metric.dense_iff.mp good u (δ/4) (by positivity)
  choose v near sample using pick
  let w (u) := (sample u).some
  let f (u) := WordBoundary.ofWord true (W (v u) (w u))
  have lc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [Metric.ball_mem_nhds x (show 0 < δ/4 by positivity)] with y hy
    apply (WordBoundary.ofWord_eq_iff _ _).mpr
    apply both
    have h := dist_triangle (v y) y x
    have k := dist_triangle (v y) x (v x)
    rw [dist_comm x (v x)] at k
    have yx := Metric.mem_ball.mp hy
    linarith only [h,k,yx,near x,near y,hδ]
  have ends := (WordBoundary.ofWord_eq_iff _ _).mp (lc.apply_eq_of_preconnectedSpace 0 1)
  exact (both _ _ (by rw [dist_comm]; linarith only [near 0,hδ]) p (w 0)).trans
    (ends.trans (both _ _ (by linarith only [near 1,hδ]) (w 1) q))

/-- Compare the ends of a collared movie fixing the material coupons. The
remaining local input compares fixed-frame, fixed-core representatives on
ordered intervals with positive central Jacobians and material displacement
and relative derivative below the given tolerance. -/
theorem StandardProjection.wordEquiv_of_short_fixed_coupon_steps
    {G : ColoredRibbonSurface C s t} (D : StandardProjection G) (I : AmbientIsotopy)
    (hc : ∀ u : unitInterval, (I.atTime u.val u.property).Collared)
    (fixed : ∀ (u : unitInterval) q p, p ∈ (G.surface.coupon q).support →
      (I.atTime u.val u.property).endpoint =ᶠ[𝓝 p] id)
    {ε : ℝ} (hε : 0 < ε) :
    let M (u : unitInterval) := (I.atTime u.val u.property).mapColoredSurface G (hc u)
    let X (u : unitInterval) := FixedCoreSample (M u) D.frame
    Dense {u | Nonempty (X u)} →
    (∀ τ r u, 0 < (G.surface.framingCoefficient I r (τ,u)).re) →
    (∀ a b : unitInterval, a ≤ b →
      (∀ τ ∈ Icc a b, ∀ q, (D.frame q).Realizes ((M τ).surface.coupon q) ∧
        ((M τ).surface.coupon q).IsBlackboard) →
      (∀ τ ∈ Icc a b, ∀ i, ∀ u : unitInterval, 0 < projectedJacobian
        ((M τ).surface.strandPatch i).param ((M τ).surface.strandCenter i u.val)) →
      (∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ p ∈ G.surface.support,
        dist (I.timeMap u.val p) (I.timeMap t.val p) < ε ∧
        ‖I.relativeDerivative t.val u.val p - ContinuousLinearMap.id ℝ Space‖ < ε) →
      ∀ (p : X a) (q : X b), WordEquiv true p.slicing.readWord q.slicing.readWord) →
    ∀ (p : X 0) (q : X 1), WordEquiv true p.slicing.readWord q.slicing.readWord := by
  intro M X good positive step p q
  obtain ⟨δ,hδ,near⟩ := I.exists_relative_time_tolerance G.surface hε
  apply compare_dense_samples (X := X) (fun _ x ↦ x.slicing.readWord) good hδ _ p q
  intro a b ab close
  apply step a b ab
  · intro τ _ i
    exact ((I.atTime τ.val τ.property).matching_mapColoredSurface G (hc τ)).coupon_frame_of_fixed_germ
      i (D.flat i) (D.coupon_blackboard i) (fixed τ i)
  · intro τ _ r u
    exact (G.surface.framingCoefficient_re_atTime I r τ u (hc τ)) ▸ positive τ r u
  · intro t ht u hu
    apply near _ t.property _ u.property
    have sep : |a.val-b.val| < δ := close
    rw [abs_lt] at sep
    rw [Real.dist_eq,abs_lt]
    change a.val ≤ t.val ∧ t.val ≤ b.val at ht
    change a.val ≤ u.val ∧ u.val ≤ b.val at hu
    constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,sep.1]

end Turaev94.RibbonGraphs
