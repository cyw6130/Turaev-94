/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.SliceRanks
public import Turaev94.RibbonGraphs.StandardPosition.NormalCoordinates
public import Turaev94.RibbonGraphs.StandardPosition.PositiveCoreFraming
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeights
import Turaev94.RibbonGraphs.Completeness.CutNeighborhoods
import Turaev94.RibbonGraphs.StandardPosition.CouponContacts
import Turaev94.RibbonGraphs.ProjectionProofs.MorseToSliced
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters

/-!
# Slicing a generic core diagram after thinning its material ribbons

At a regular sample the frame rectangles, crossing parameters and extremal
parameters determine the event levels before the widths are contracted.
Ambient thinning fixes these data, including the height germ at the angular
seam of every annulus. The resulting full-width blackboard surface can be
sliced at the original events.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- The height of the specified end of an event before choosing ribbon widths. -/
noncomputable def Event.baseHeight (F : Fin G.surface.coupons → CouponFrame) (side : Base) : Event G → ℝ
  | .coupon q => (F q).baseHeight side
  | .crossing p _ | .minimum p | .maximum p => (G.surface.location p).2

/-- Count the ordinary core branches strictly to the left of an event at its
central height, using only its material core diagram and the coupon frames. -/
noncomputable def Event.coreRank (F : Fin G.surface.coupons → CouponFrame) (e : Event G) : ℕ :=
  let x := match e with
    | .coupon q => (F q).left
    | .crossing p _ | .minimum p | .maximum p => (G.surface.location p).1
  let z := (e.baseHeight F .bottom + e.baseHeight F .top)/2
  ∑ i : G.surface.Strand, {u ∈ G.surface.coreDomain i | (G.surface.projectedCore i u).2 = z ∧
    (G.surface.projectedCore i u).1 < x}.ncard

/-- A regular Morse core picture with isolated events and positive central framing
has a complete blackboard slicing with precisely the same space curves, coupon
frames, and events. -/
theorem exists_slicing_of_positive_core_framing (F : Fin G.surface.coupons → CouponFrame)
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
    (isolated : ∀ e f : Event G, e.Occurs → f.Occurs → e ≠ f →
      e.baseHeight F .top < f.baseHeight F .bottom ∨ f.baseHeight F .top < e.baseHeight F .bottom) :
    ∃ (I : AmbientIsotopy) (hi : I.FixesCollars) (D : StandardProjection (G.moved I hi))
      (d : D.SlicedProjection), D.frame = F ∧
      (∀ i u, G.surface.AdmissibleParameter i u →
        (G.moved I hi).surface.coreCurve i u = G.surface.coreCurve i u) ∧
      (∀ e : Event G, (Event.moveEquiv I hi e).lower D = e.baseHeight F .bottom ∧
        (Event.moveEquiv I hi e).upper D = e.baseHeight F .top) ∧
      (∀ e : Event G, Event.moveEquiv I hi e ∈ d.slices.events ↔ e.Occurs) ∧
      ∀ S : HorizontalSlice D, ∃ f : LocalFeature G,
        Event.moveEquiv I hi f.event = S.feature.event ∧ f.read = S.feature.read ∧
        S.rank = f.event.coreRank F := by
  obtain ⟨I,hi,germ,core,bands,rings⟩ := G.surface.exists_blackboard_of_positive_cores black
    (fun b ↦ width (.inl b)) (fun a ↦ width (.inr a))
  let H := G.moved I hi
  let M := H.surface
  let m := G.surface.movedCorePoints I hi
  have idx (p : G.surface.CorePoint) : (m p).1 = p.1 := by obtain ⟨_ | _,_⟩ := p <;> rfl
  have arg (p : G.surface.CorePoint) : (m p).2.val = p.2.val := by obtain ⟨_ | _,_⟩ := p <;> rfl
  have fixed (i : G.surface.Strand) (u : ℝ) (hu : G.surface.AdmissibleParameter i u) :
      M.coreCurve i u = G.surface.coreCurve i u := by
    rw [show M.coreCurve i = I.endpoint ∘ G.surface.coreCurve i from G.surface.moved_coreCurve I hi i]
    let p := G.surface.corePointAt i u hu
    have he := G.surface.coreCurve_corePointAt i u hu
    change I.endpoint (G.surface.coreCurve i u) = G.surface.coreCurve i u
    rw [← he]
    exact core i p.2.val (G.surface.coreParam_mem_Icc p)
  have onArc (i : G.surface.Strand) : EqOn (M.projectedCore i) (G.surface.projectedCore i) (Icc 0 1) :=
    fun u hu ↦ congrArg picture (fixed i u (G.surface.admissibleParameter_of_mem_Icc i hu))
  have loc (p : G.surface.CorePoint) : M.location (m p) = G.surface.location p := by
    unfold RibbonSurface.location
    rw [arg,idx]
    exact onArc p.1 (G.surface.coreParam_mem_Icc p)
  have tan (p : G.surface.CorePoint) : M.tangent (m p) = G.surface.tangent p := by
    unfold RibbonSurface.tangent
    rw [arg,idx]
    have mem := G.surface.coreParam_mem_Icc p
    have ud := uniqueDiffOn_Icc_zero_one p.2.val mem
    exact (((M.contDiff_projectedCore p.1).differentiable (by decide) _).derivWithin ud).symm.trans
      ((derivWithin_congr (onArc p.1) (onArc p.1 mem)).trans
        (((G.surface.contDiff_projectedCore p.1).differentiable (by decide) _).derivWithin ud))
  have depth (p : G.surface.CorePoint) : M.depthCoord (m p) = G.surface.depthCoord p := by
    unfold RibbonSurface.depthCoord
    rw [arg,idx]
    exact congrArg (fun x : Space ↦ x.2.1) (fixed _ _ (G.surface.admissibleParameter_of_mem_Icc _ (G.surface.coreParam_mem_Icc p)))
  have over (p q : G.surface.CorePoint) : M.Overcrossing (m p) (m q) ↔ G.surface.Overcrossing p q := by
    simp only [RibbonSurface.Overcrossing,loc,depth]
  have forms (q) := G.surface.coupon_moved_of_fixed_germ I hi q (flat q) (black q) (germ q)
  have hit (p : M.CorePoint) (q) : M.location p ∈ (F q).rectangle ↔ M.AttachedAt p q := by
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [loc,contacts]
    obtain ⟨b | j,u⟩ := p <;> rfl
  let D : StandardProjection H := {
    frame := F
    flat q := (forms q).1
    coupon_blackboard q := (forms q).2
    disjoint_frames := frames
    band_blackboard := bands
    annulus_blackboard := rings
    coupon_contacts := hit
    regular p := by
      obtain ⟨p,rfl⟩ := m.surjective p
      rw [tan]; exact regular p
    separated_depth := fun _ _ ↦ M.depthCoord_ne_of_location_eq
    transverse := fun p q h ↦ by
      obtain ⟨p,rfl⟩ := m.surjective p
      obtain ⟨q,rfl⟩ := m.surjective q
      rw [tan,tan]; exact (cross p q ((over p q).mp h)).1
    double_points := fun p q r h eq ↦ by
      obtain ⟨p,rfl⟩ := m.surjective p
      obtain ⟨q,rfl⟩ := m.surjective q
      obtain ⟨r,rfl⟩ := m.surjective r
      exact ((cross p q ((over p q).mp h)).2 r ((loc r).symm.trans (eq.trans (loc p)))).imp (congrArg m) (congrArg m)
    interior_crossings := fun _ _ ↦ M.interior_of_overcrossing F (fun q ↦ (forms q).1) hit }
  have interior (p : G.surface.CorePoint) : M.InteriorParameter (m p) ↔ G.surface.InteriorParameter p := by
    obtain ⟨b | j,u⟩ := p <;> rfl
  have height (p : G.surface.CorePoint) (hp : G.surface.InteriorParameter p) :
      M.heightFunction p.1 =ᶠ[𝓝 p.2.val] G.surface.heightFunction p.1 := by
    suffices h : ∀ᶠ u in 𝓝 p.2.val, G.surface.AdmissibleParameter p.1 u from
      h.mono fun u hu ↦ congrArg (fun x : Space ↦ x.2.2) (fixed p.1 u hu)
    obtain ⟨b | j,u⟩ := p
    · exact Icc_mem_nhds hp.1 hp.2
    · exact Eventually.of_forall fun _ ↦ trivial
  have occurs (e : Event G) : (Event.moveEquiv I hi e).Occurs ↔ e.Occurs := by
    cases e with
    | coupon => rfl
    | crossing p q =>
      obtain ⟨_ | _,_⟩ := p <;> obtain ⟨_ | _,_⟩ := q <;> exact over _ _
    | minimum p =>
      change M.InteriorParameter (m p) ∧ IsLocalMin (M.heightFunction (m p).1) (m p).2.val ↔ _
      rw [arg,idx,interior]
      exact ⟨fun h ↦ ⟨h.1,h.2.congr (height p h.1)⟩,fun h ↦ ⟨h.1,h.2.congr (height p h.1).symm⟩⟩
    | maximum p =>
      change M.InteriorParameter (m p) ∧ IsLocalMax (M.heightFunction (m p).1) (m p).2.val ↔ _
      rw [arg,idx,interior]
      exact ⟨fun h ↦ ⟨h.1,h.2.congr (height p h.1)⟩,fun h ↦ ⟨h.1,h.2.congr (height p h.1).symm⟩⟩
  have levels (e : Event G) : (Event.moveEquiv I hi e).lower D = e.baseHeight F .bottom ∧
      (Event.moveEquiv I hi e).upper D = e.baseHeight F .top := by
    cases e with
    | coupon => exact ⟨rfl,rfl⟩
    | crossing p _ | minimum p | maximum p =>
      obtain ⟨_ | _,_⟩ := p <;> exact ⟨congrArg Prod.snd (loc _),congrArg Prod.snd (loc _)⟩
  obtain ⟨finite,crit,mn,mx⟩ := finite_and_extrema_of_morse_cores H (fun p hz ↦ by
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [tan] at hz
    obtain ⟨inner,nz⟩ := morse p hz
    change M.InteriorParameter (m p) ∧ deriv (deriv (M.heightFunction _)) _ ≠ 0
    rw [arg,idx]
    exact ⟨(interior p).mpr inner,(height p inner).deriv.deriv_eq ▸ nz⟩)
  have gen : D.IsGeneric := by
    refine ⟨?_,?_,crit,mn,mx⟩
    · apply ((((D.finite_overcrossings.image (fun pq ↦ Event.crossing pq.1 pq.2)).union
        (finite.image Event.minimum)).union (finite.image Event.maximum)).union (finite_range Event.coupon)).subset
      intro e he
      cases e with
      | coupon q => exact Or.inr ⟨q,rfl⟩
      | crossing p q => exact Or.inl (.inl (.inl ⟨(p,q),he,rfl⟩))
      | minimum p => exact Or.inl (.inl (.inr ⟨p,(M.deriv_heightFunction p).symm.trans he.2.deriv_eq_zero,rfl⟩))
      | maximum p => exact Or.inl (.inr ⟨p,(M.deriv_heightFunction p).symm.trans he.2.deriv_eq_zero,rfl⟩)
    · intro e f
      obtain ⟨a,rfl⟩ := (Event.moveEquiv I hi).surjective e
      obtain ⟨b,rfl⟩ := (Event.moveEquiv I hi).surjective f
      intro ha hb ne
      rw [(levels a).1,(levels b).1,(levels a).2,(levels b).2]
      exact isolated a b ((occurs a).mp ha) ((occurs b).mp hb) (fun eq ↦ ne (congrArg _ eq))
  obtain ⟨d⟩ := gen.nonempty_slicedProjection
  have read (f : LocalFeature H) : ∃ g : LocalFeature G, Event.moveEquiv I hi g.event = f.event ∧ g.read = f.read := by
    have dir (p : G.surface.CorePoint) : M.direction (m p).1 = G.surface.direction p.1 := by
      obtain ⟨_ | _,_⟩ := p <;> rfl
    have color (p : G.surface.CorePoint) : strandColor H (m p).1 = strandColor G p.1 := by
      obtain ⟨_ | _,_⟩ := p <;> rfl
    have rc (p : G.surface.CorePoint) (a b) : regularColor H (m p) a = regularColor G p b := by
      unfold regularColor
      erw [dir p,tan p,color p]
    cases f with
    | coupon q => exact ⟨.coupon q,rfl,rfl⟩
    | crossing p q ho hp hq =>
      obtain ⟨p,rfl⟩ := m.surjective p
      obtain ⟨q,rfl⟩ := m.surjective q
      refine ⟨.crossing p q ((over p q).mp ho) (tan p ▸ hp) (tan q ▸ hq),rfl,?_⟩
      simp only [LocalFeature.read]
      have slopes : (G.surface.tangent q).1 / (G.surface.tangent q).2 <
          (G.surface.tangent p).1 / (G.surface.tangent p).2 ↔
          (M.tangent (m q)).1 / (M.tangent (m q)).2 < (M.tangent (m p)).1 / (M.tangent (m p)).2 := by
        rw [tan p,tan q]
      erw [rc p hp (tan p ▸ hp),rc q hq (tan q ▸ hq)]
      exact if_congr slopes rfl rfl
    | minimum p h =>
      obtain ⟨p,rfl⟩ := m.surjective p
      refine ⟨.minimum p ((occurs (.minimum p)).mp h),rfl,?_⟩
      simp only [LocalFeature.read]
      erw [dir p,tan p,color p]
    | maximum p h =>
      obtain ⟨p,rfl⟩ := m.surjective p
      refine ⟨.maximum p ((occurs (.maximum p)).mp h),rfl,?_⟩
      simp only [LocalFeature.read]
      erw [dir p,tan p,color p]
  refine ⟨I,hi,D,d,rfl,fixed,levels,fun e ↦ (d.complete _).trans (occurs e),?_⟩
  intro S
  obtain ⟨f,ev,letter⟩ := read S.feature
  refine ⟨f,ev,letter,?_⟩
  rw [HorizontalSlice.rank,S.leftContext.length_eq_sum_ncard,← ev,(levels f.event).1,(levels f.event).2]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Set.ncard
  ext u
  have dom : M.coreDomain i = G.surface.coreDomain i := by cases i <;> rfl
  simp only [mem_ofPred_eq,mem_Iio]
  erw [dom]
  refine and_congr_right fun hu ↦ ?_
  have mem := G.surface.coreParam_mem_Icc (⟨i,u,hu⟩ : G.surface.CorePoint)
  erw [onArc i mem]
  cases f.event with
  | coupon q => rfl
  | crossing p _ | minimum p | maximum p =>
    change _ ∧ _ < (M.location (m p)).1 ↔ _
    rw [loc]

end Turaev94.RibbonGraphs.StandardProjection
