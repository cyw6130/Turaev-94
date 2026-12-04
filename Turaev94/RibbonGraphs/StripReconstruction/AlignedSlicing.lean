/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CoreEnds
public import Turaev94.RibbonGraphs.StripReconstruction.SlicingTransport
import Turaev94.RibbonGraphs.RealizationProofs.StrandCharts
import Turaev94.RibbonGraphs.Soundness.RegularCuts
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices

/-!
# Moving free core endpoints without changing a slicing

The band charts are adjusted inside the product collars. They preserve physical
height at every parameter. Throughout the event intervals they agree with the old
charts, and inside the collars all sheets have depth zero.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection Set Function Filter
open scoped Topology

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem exists_event_margin (d : D.SlicedProjection) :
    ∃ ε > 0, (∀ e : Event G, e.Occurs → Icc (e.lower D) (e.upper D) ⊆ Ioo ε (1-ε)) ∧
      ∀ x ∈ G.surface.support, x.2.2 ∉ Ioo ε (1-ε) → x.2.1 = 0 := by
  obtain ⟨δ,pos,_,lo,hi⟩ := G.surface.collars
  let margin (e : Event G) := min (e.lower D) (1-e.upper D)
  obtain ⟨r,hr,bound⟩ := (d.generic.finite.image margin).isCompact.exists_forall_le'
    continuous_id.continuousOn (by
      rintro _ ⟨e,he,rfl⟩
      have inside := e.height_interval_subset_interior he (D := D)
      exact lt_min (inside (left_mem_Icc.mpr (e.lower_le_upper D))).1
        (sub_pos.mpr (inside (right_mem_Icc.mpr (e.lower_le_upper D))).2))
  let ε := min δ (r/2)
  have small : ε < r := (min_le_right ..).trans_lt (half_lt_self hr)
  have collar : ε ≤ δ := min_le_left ..
  refine ⟨ε,lt_min pos (half_pos hr),fun e he z hz ↦ ?_,fun x hx hz ↦ ?_⟩
  · have h : r ≤ margin e := bound _ (mem_image_of_mem margin he)
    exact ⟨small.trans_le ((h.trans (min_le_left ..)).trans hz.1),
      by linarith only [small,h.trans (min_le_right (e.lower D) (1-e.upper D)),hz.2]⟩
  · have slab := G.surface.in_slab x hx
    by_cases b : x.2.2 ≤ ε
    · obtain ⟨i,mem⟩ := (lo x ⟨slab.1,b.trans collar⟩).mp hx
      exact mem.2.1
    · have h := le_of_not_gt (fun h ↦ hz ⟨lt_of_not_ge b,h⟩)
      obtain ⟨i,mem⟩ := (hi x ⟨by linarith only [collar,h],slab.2⟩).mp hx
      exact mem.2.1

variable (φ : Fin G.surface.bands → BandReparam)

private noncomputable def charts : G.surface.StrandCharts where
  band b := (G.surface.band b).reparam (φ b)
  annulus := G.surface.annulus
  annulus_support _ := rfl
  annulus_orientation _ := rfl
  annulus_direction _ := rfl
  band_eq b := {
    start := rfl
    support := by
      change ((G.surface.band b).param ∘ (φ b).toFun) '' unitSquare = _
      rw [image_comp,(φ b).bijective.image_eq]
      rfl
    orientation := (G.surface.band b).toSmoothPatch.reparam_orientedSupport _
    direction := (G.surface.band b).reparam_directedSide _
    bases := (G.surface.band b).reparam_base _ }

private noncomputable def recharted : ColoredRibbonSurface C s t :=
  { G with surface := (charts φ).surface }


private theorem recharted_matching : Nonempty (ColoredMatching AmbientIsotopy.refl G (recharted φ)) := by
  refine ⟨{ (ColoredMatching.refl G) with
    coupon_boundary := fun q a ↦ by cases a <;> rfl
    coupon_color := fun _ ↦ HEq.rfl
    band_surface := fun b ↦ ?_, band_bases := fun b ↦ ?_ }⟩
  · rw [AmbientIsotopy.tangentEndpoint_refl,image_id]
    exact ((charts φ).band_eq b).orientation.symm
  · exact ⟨Equiv.refl _,rfl,fun e ↦ (image_id' _).trans (((charts φ).band_eq b).bases e).symm⟩

private def corePoints : G.surface.CorePoint ≃ ((recharted φ).surface).CorePoint where
  toFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,u⟩ := p <;> exact u.property⟩
  invFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,u⟩ := p <;> exact u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {ε : ℝ} (keep : ∀ b p, p ∈ unitSquare →
  (((G.surface.band b).reparam (φ b)).param p).2.2 = ((G.surface.band b).param p).2.2 ∧
    (((G.surface.band b).param p).2.2 ∈ Icc ε (1-ε) → (φ b).toFun p = p))

include keep in
private theorem height_on (r : G.surface.Strand) :
    EqOn (((recharted φ).surface).heightFunction r) (G.surface.heightFunction r) (Icc 0 1) := by
  intro u hu
  cases r with
  | inl b => exact (keep b (1/2,u) ⟨by norm_num,hu⟩).1
  | inr => rfl

include keep in
private theorem curve_on (r : G.surface.Strand) {u : ℝ} (hu : u ∈ Icc 0 1)
    (hz : G.surface.heightFunction r u ∈ Icc ε (1-ε)) :
    ((recharted φ).surface).coreCurve r u = G.surface.coreCurve r u := by
  cases r with
  | inl b => exact congrArg (G.surface.band b).param ((keep b (1/2,u) ⟨by norm_num,hu⟩).2 hz)
  | inr => rfl

include keep in
private theorem velocity_height (p : G.surface.CorePoint) :
    (((recharted φ).surface).tangent (corePoints φ p)).2 = (G.surface.tangent p).2 := by
  rw [← ((recharted φ).surface).deriv_heightFunction,← G.surface.deriv_heightFunction]
  let u := p.2.val
  have h := height_on φ keep p.1
  have mem := G.surface.coreParam_mem_Icc p
  have ud := uniqueDiffOn_Icc_zero_one u mem
  apply ((((recharted φ).surface).contDiff_projectedCore p.1).snd.differentiable (by decide) u).derivWithin ud |>.symm.trans
  exact (derivWithin_congr h (h mem)).trans
    (((G.surface.contDiff_projectedCore p.1).snd.differentiable (by decide) u).derivWithin ud)

include keep in
private theorem velocity_at_level (p : G.surface.CorePoint) (hz : (G.surface.location p).2 ∈ Ioo ε (1-ε)) :
    ((recharted φ).surface).tangent (corePoints φ p) = G.surface.tangent p := by
  let u := p.2.val
  have mem := G.surface.coreParam_mem_Icc p
  have ud := uniqueDiffOn_Icc_zero_one u mem
  have near : ∀ᶠ v in 𝓝 u, G.surface.heightFunction p.1 v ∈ Ioo ε (1-ε) :=
    (G.surface.contDiff_projectedCore p.1).continuous.snd.continuousAt (isOpen_Ioo.mem_nhds hz)
  have eq : ((recharted φ).surface).projectedCore p.1 =ᶠ[𝓝[Icc 0 1] u] G.surface.projectedCore p.1 := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv hv'
    exact congrArg picture (curve_on φ keep p.1 hv' (Ioo_subset_Icc_self hv))
  exact (((((recharted φ).surface).contDiff_projectedCore p.1).differentiable (by decide) u).derivWithin ud).symm.trans
    ((eq.derivWithin_eq_of_mem mem).trans (((G.surface.contDiff_projectedCore p.1).differentiable (by decide) u).derivWithin ud))

variable (middle : ∀ e : Event G, e.Occurs → Icc (e.lower D) (e.upper D) ⊆ Ioo ε (1-ε))
  (flat : ∀ x ∈ G.surface.support, x.2.2 ∉ Ioo ε (1-ε) → x.2.1 = 0)

include keep in
private theorem same_height (p : G.surface.CorePoint) :
    (((recharted φ).surface).location (corePoints φ p)).2 = (G.surface.location p).2 :=
  height_on φ keep p.1 (G.surface.coreParam_mem_Icc p)

include keep in
private theorem same_location (p : G.surface.CorePoint) (hz : (G.surface.location p).2 ∈ Ioo ε (1-ε)) :
    ((recharted φ).surface).location (corePoints φ p) = G.surface.location p :=
  congrArg picture (curve_on φ keep p.1 (G.surface.coreParam_mem_Icc p) (Ioo_subset_Icc_self hz))

include keep flat in
private theorem same_crossing (p q : G.surface.CorePoint) :
    ((recharted φ).surface).Overcrossing (corePoints φ p) (corePoints φ q) ↔ G.surface.Overcrossing p q := by
  by_cases mid : (G.surface.location p).2 ∈ Ioo ε (1-ε)
  · by_cases eq : (G.surface.location p).2 = (G.surface.location q).2
    · have old (r : G.surface.CorePoint) (hr : (G.surface.location r).2 ∈ Ioo ε (1-ε)) :
          ((recharted φ).surface).depthCoord (corePoints φ r) = G.surface.depthCoord r :=
        congrArg (fun (x : Space) ↦ x.2.1) (curve_on φ keep _ (G.surface.coreParam_mem_Icc r)
          (Ioo_subset_Icc_self hr))
      simp only [RibbonSurface.Overcrossing,same_location φ keep p mid,same_location φ keep q (eq ▸ mid),
        old p mid,old q (eq ▸ mid)]
    · refine iff_of_false (fun h ↦ eq ?_) (fun h ↦ eq (congrArg Prod.snd h.1))
      exact (same_height φ keep p).symm.trans ((congrArg Prod.snd h.1).trans (same_height φ keep q))
  · have zero (r : G.surface.CorePoint) (hr : (G.surface.location r).2 ∉ Ioo ε (1-ε)) :
        G.surface.depthCoord r = 0 ∧ ((recharted φ).surface).depthCoord (corePoints φ r) = 0 := by
      have mem := ((recharted φ).surface).core_mem_support (corePoints φ r)
      exact ⟨flat _ (G.surface.core_mem_support r) hr,flat _ ((charts φ).support_eq ▸ mem)
        (fun h ↦ hr ((same_height φ keep r) ▸ h))⟩
    have hp := zero p mid
    constructor
    · intro h
      have eq := (same_height φ keep p).symm.trans ((congrArg Prod.snd h.1).trans (same_height φ keep q))
      exact False.elim ((hp.2.trans (zero q (eq ▸ mid)).2.symm).not_lt h.2)
    · intro h
      exact False.elim ((hp.1.trans (zero q (h.1 ▸ mid)).1.symm).not_lt h.2)

private theorem reparam_black (hb : ∀ i, (G.surface.band i).IsBlackboard) (b) : (((recharted φ).surface).band b).IsBlackboard := by
  intro p hp
  rw [pictureArea_eq_orientedVolume]
  change 0 < orientedVolume (fderiv ℝ ((G.surface.band b).param ∘ (φ b).toFun) p _)
    (fderiv ℝ ((G.surface.band b).param ∘ (φ b).toFun) p _) _
  rw [fderiv_comp _ ((G.surface.band b).smooth.differentiable (by decide) _) ((φ b).smooth.differentiable (by decide) _)]
  simp only [ContinuousLinearMap.comp_apply,orientedVolume_comp_strip]
  exact mul_pos ((φ b).positive p hp) ((G.surface.band b).toSmoothPatch.isBlackboard_iff_positivelyOriented.mp
    (hb b) _ ((φ b).bijective.mapsTo hp))

private def alignedProjection (gen : D.IsGeneric) : StandardProjection (recharted φ) where
  frame := D.frame
  flat := D.flat
  disjoint_frames := D.disjoint_frames
  band_blackboard := reparam_black φ D.band_blackboard
  annulus_blackboard := D.annulus_blackboard
  coupon_blackboard := D.coupon_blackboard
  regular p := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    intro eq
    have hz := (velocity_height φ keep p).symm.trans (congrArg Prod.snd eq)
    have mid : (G.surface.location p).2 ∈ Ioo ε (1-ε) := by
      obtain h|h := gen.critical_extremum p hz <;> exact middle _ h ⟨le_rfl,le_rfl⟩
    exact D.regular p ((velocity_at_level φ keep p mid).symm.trans eq)
  separated_depth _ _ ne eq := ((recharted φ).surface).depthCoord_ne_of_location_eq ne eq
  double_points p q r h eq := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    obtain ⟨q,rfl⟩ := (corePoints φ).surjective q
    obtain ⟨r,rfl⟩ := (corePoints φ).surjective r
    have src := (same_crossing φ keep flat p q).mp h
    have hp : (G.surface.location p).2 ∈ Ioo ε (1-ε) := middle (.crossing p q) src ⟨le_rfl,le_rfl⟩
    have level := (same_height φ keep r).symm.trans ((congrArg Prod.snd eq).trans (same_height φ keep p))
    rw [same_location φ keep p hp,same_location φ keep r (level.symm ▸ hp)] at eq
    exact (D.double_points p q r src eq).imp (congrArg _) (congrArg _)
  transverse p q h := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    obtain ⟨q,rfl⟩ := (corePoints φ).surjective q
    have src := (same_crossing φ keep flat p q).mp h
    have hp : (G.surface.location p).2 ∈ Ioo ε (1-ε) := middle (.crossing p q) src ⟨le_rfl,le_rfl⟩
    rw [velocity_at_level φ keep p hp,velocity_at_level φ keep q (src.1 ▸ hp)]
    exact D.transverse p q src
  interior_crossings p q h := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    obtain ⟨q,rfl⟩ := (corePoints φ).surjective q
    have ⟨hp,hq⟩ := D.interior_crossings p q ((same_crossing φ keep flat p q).mp h)
    constructor
    · obtain ⟨b|a,u⟩ := p <;> exact hp
    · obtain ⟨b|a,u⟩ := q <;> exact hq
  coupon_contacts p q := by
    change Fin G.surface.coupons at q
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    have attached : ((recharted φ).surface).AttachedAt (corePoints φ p) q ↔ G.surface.AttachedAt p q := by
      obtain ⟨b|a,u⟩ := p <;> rfl
    rw [attached,← D.coupon_contacts p q]
    constructor
    · intro hp
      have hz := middle (.coupon q) trivial (show (G.surface.location p).2 ∈ _ from
        (same_height φ keep p) ▸ hp.2)
      rwa [same_location φ keep p hz] at hp
    · intro hp
      rwa [same_location φ keep p (middle (.coupon q) trivial hp.2)]

include keep in
private theorem height_germ (p : G.surface.CorePoint) (hp : G.surface.InteriorParameter p) :
    ((recharted φ).surface).heightFunction p.1 =ᶠ[𝓝 p.2.val] G.surface.heightFunction p.1 := by
  obtain ⟨b|a,u⟩ := p
  · filter_upwards [Icc_mem_nhds hp.1 hp.2] with v hv
    exact height_on φ keep (.inl b) hv
  · exact EventuallyEq.rfl

private def alignedEvents : Event G ≃ Event (recharted φ) where
  toFun
    | .crossing p q => .crossing (corePoints φ p) (corePoints φ q)
    | .minimum p => .minimum (corePoints φ p)
    | .maximum p => .maximum (corePoints φ p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((corePoints φ).symm p) ((corePoints φ).symm q)
    | .minimum p => .minimum ((corePoints φ).symm p)
    | .maximum p => .maximum ((corePoints φ).symm p)
    | .coupon q => .coupon q
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private theorem core_interior (p : G.surface.CorePoint) :
    ((recharted φ).surface).InteriorParameter (corePoints φ p) ↔ G.surface.InteriorParameter p := by
  obtain ⟨b|a,u⟩ := p <;> rfl

include keep flat in
private theorem aligned_occurs (e : Event G) : (alignedEvents φ e).Occurs ↔ e.Occurs := by
  cases e with
  | crossing p q => exact same_crossing φ keep flat p q
  | coupon => rfl
  | minimum p =>
    change ((recharted φ).surface).InteriorParameter (corePoints φ p) ∧ IsLocalMin (((recharted φ).surface).heightFunction p.1) p.2.val ↔ _
    rw [core_interior]
    exact and_congr_right fun hp ↦ (height_germ φ keep p hp).isLocalMin_iff
  | maximum p =>
    change ((recharted φ).surface).InteriorParameter (corePoints φ p) ∧ IsLocalMax (((recharted φ).surface).heightFunction p.1) p.2.val ↔ _
    rw [core_interior]
    exact and_congr_right fun hp ↦ (height_germ φ keep p hp).isLocalMax_iff

variable (gen : D.IsGeneric)

private theorem levels (e : Event G) :
    (alignedEvents φ e).lower (alignedProjection φ keep middle flat gen) = e.lower D ∧ (alignedEvents φ e).upper (alignedProjection φ keep middle flat gen) = e.upper D := by
  cases e with
  | coupon => exact ⟨rfl,rfl⟩
  | crossing p _ | minimum p | maximum p => exact ⟨same_height φ keep p,same_height φ keep p⟩

private theorem sides (e : Event G) (he : e.Occurs) :
    (alignedEvents φ e).left (alignedProjection φ keep middle flat gen) = e.left D ∧ (alignedEvents φ e).right (alignedProjection φ keep middle flat gen) = e.right D := by
  cases e with
  | coupon => exact ⟨rfl,rfl⟩
  | crossing p _ | minimum p | maximum p =>
    have h := congrArg Prod.fst (same_location φ keep p (middle _ he ⟨le_rfl,le_rfl⟩))
    exact ⟨h,h⟩

private theorem aligned_generic : (alignedProjection φ keep middle flat gen).IsGeneric where
  finite := (gen.finite.image (alignedEvents φ)).subset (by
    intro f hf
    obtain ⟨e,rfl⟩ := (alignedEvents φ).surjective f
    exact ⟨e,(aligned_occurs φ keep flat e).mp hf,rfl⟩)
  isolated e f he hf ne := by
    obtain ⟨e,rfl⟩ := (alignedEvents φ).surjective e
    obtain ⟨f,rfl⟩ := (alignedEvents φ).surjective f
    rw [(levels φ keep middle flat gen e).2,(levels φ keep middle flat gen f).2,
      (levels φ keep middle flat gen e).1,(levels φ keep middle flat gen f).1]
    exact gen.isolated e f ((aligned_occurs φ keep flat e).mp he) ((aligned_occurs φ keep flat f).mp hf)
      (fun eq ↦ ne (congrArg _ eq))
  critical_extremum p hz := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    rw [velocity_height φ keep p] at hz
    exact (gen.critical_extremum p hz).imp ((aligned_occurs φ keep flat (.minimum p)).mpr)
      ((aligned_occurs φ keep flat (.maximum p)).mpr)
  min_nondegenerate p h := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    have src := (aligned_occurs φ keep flat (.minimum p)).mp h
    change 0 < deriv (deriv (((recharted φ).surface).heightFunction p.1)) p.2.val
    rw [(height_germ φ keep p src.1).deriv.deriv_eq]
    exact gen.min_nondegenerate p src
  max_nondegenerate p h := by
    obtain ⟨p,rfl⟩ := (corePoints φ).surjective p
    have src := (aligned_occurs φ keep flat (.maximum p)).mp h
    change deriv (deriv (((recharted φ).surface).heightFunction p.1)) p.2.val < 0
    rw [(height_germ φ keep p src.1).deriv.deriv_eq]
    exact gen.max_nondegenerate p src

private def alignedFeature : LocalFeature G → LocalFeature (recharted φ)
  | .crossing p q h hp hq => .crossing (corePoints φ p) (corePoints φ q)
      ((same_crossing φ keep flat p q).mpr h) (by rw [velocity_height φ keep]; exact hp)
      (by rw [velocity_height φ keep]; exact hq)
  | .minimum p h => .minimum _ ((aligned_occurs φ keep flat (.minimum p)).mpr h)
  | .maximum p h => .maximum _ ((aligned_occurs φ keep flat (.maximum p)).mpr h)
  | .coupon q => .coupon q

include keep in
private theorem same_color (p : G.surface.CorePoint) (a b) :
    regularColor (recharted φ) (corePoints φ p) a = regularColor G p b := by
  unfold regularColor
  rw [velocity_height φ keep]
  obtain ⟨j|i,u⟩ := p <;> rfl

include middle in
private theorem same_read (f : LocalFeature G) : (alignedFeature φ keep flat f).read = f.read := by
  cases f with
  | coupon => rfl
  | minimum p h | maximum p h =>
    dsimp only [alignedFeature,LocalFeature.read]
    rw [velocity_at_level φ keep p (middle _ h ⟨le_rfl,le_rfl⟩)]
    obtain ⟨b|a,v⟩ := p <;> rfl
  | crossing p q h hp hq =>
    dsimp only [alignedFeature,LocalFeature.read]
    erw [same_color φ keep p _ hp,same_color φ keep q _ hq]
    have hz := middle (.crossing p q) h (left_mem_Icc.mpr le_rfl)
    simp only [velocity_at_level φ keep p hz,velocity_at_level φ keep q (h.1 ▸ hz)]

/-- A complete slicing admits charts with every free core endpoint at the standard
midpoint. The charts preserve every material height, the colored surface up to
the stationary matching, and the literal read word. -/
theorem exists_slicing_aligned_free_ends (d : D.SlicedProjection) :
    ∃ (K : ColoredRibbonSurface C s t) (E : StandardProjection K) (v : E.SlicedProjection),
      K.surface.support = G.surface.support ∧ Nonempty (ColoredMatching AmbientIsotopy.refl G K) ∧
      v.readWord = d.readWord ∧ v.eventExtents = d.eventExtents ∧
      ∀ (plane : Base) (i : Fin (plane.slots s.length t.length)),
        let endpt := K.surface.freeEnd plane i
        (K.surface.band endpt.1).param (1/2,endpt.2.coordinate) = ((i.val : ℝ)+1,0,plane.coordinate) := by
  obtain ⟨ε,pos,mid,plane⟩ := exists_event_margin d
  obtain ⟨ψ,k,hit⟩ := G.surface.exists_reparam_free_ends_preserving_height pos
  let F := alignedFeature ψ k plane
  have feature_event (f : LocalFeature G) : (F f).event = alignedEvents ψ f.event := by cases f <;> rfl
  obtain ⟨v,_,word⟩ := d.exists_slicing_of_event_equiv (aligned_generic ψ k mid plane d.generic)
    (corePoints ψ) (alignedEvents ψ) F (aligned_occurs ψ k plane)
    (levels ψ k mid plane d.generic) (sides ψ k mid plane d.generic)
    (fun f ↦ ⟨feature_event f,same_read ψ k mid plane f⟩) (same_height ψ k)
    (fun e he p hz ↦ same_location ψ k p (mid e he hz)) (velocity_height ψ k) (same_color ψ k)
  have extents := d.eventExtents_eq_of_event_equiv v (alignedEvents ψ)
    (aligned_occurs ψ k plane) (levels ψ k mid plane d.generic)
  exact ⟨_,_,v,(charts ψ).support_eq,recharted_matching ψ,word,extents,hit⟩

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
