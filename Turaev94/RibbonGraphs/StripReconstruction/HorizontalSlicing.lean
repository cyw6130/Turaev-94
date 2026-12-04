/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
public import Turaev94.RibbonGraphs.StripReconstruction.SlicingTransport
import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Transport of a slicing across horizontal straightening

An increasing horizontal change at each height preserves projected coincidences,
depth order and the height functions of all cores. When it is stationary at the
levels occupied by events, it also preserves the local readings and the ordered
cut contexts. The transported slicing belongs to the moved colored surface.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set Function Filter StandardProjection
open scoped Topology

namespace AmbientIsotopy

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
  {D : StandardProjection G} (I : AmbientIsotopy) (c : I.Collared)

private def cutPoints : G.surface.CorePoint ≃ (I.mapColoredSurface G c).surface.CorePoint where
  toFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,v⟩ := p <;> exact v.property⟩
  invFun p := ⟨p.1,p.2.val,by obtain ⟨b|a,v⟩ := p <;> exact v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mapped_core (r : G.surface.Strand) :
    (I.mapColoredSurface G c).surface.coreCurve r = I.endpoint ∘ G.surface.coreCurve r := by cases r <;> rfl

variable (hor : ∀ z : ℝ, ∃ f : ℝ → ℝ, StrictMono f ∧ ∀ x y, I.endpoint (x,y,z) = (f x,y,z))

include hor

private theorem depth_height_eq (p : Space) : (I.endpoint p).2 = p.2 := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨_,_,hf⟩ := hor z
  rw [hf]

private theorem picture_eq_iff (p q : Space) :
    picture (I.endpoint p) = picture (I.endpoint q) ↔ picture p = picture q := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨a,b,w⟩ := q
  obtain ⟨f,inc,hf⟩ := hor z
  obtain ⟨g,_,hg⟩ := hor w
  constructor
  · intro eq
    have hz : z = w := by rw [hf,hg] at eq; exact congrArg Prod.snd eq
    subst w
    rw [hf,hf] at eq
    exact Prod.ext (inc.injective (congrArg Prod.fst eq)) rfl
  · intro eq
    obtain rfl : z = w := congrArg Prod.snd eq
    obtain rfl : x = a := congrArg Prod.fst eq
    rw [hf,hf]
    rfl

private theorem mapped_height_function (r : G.surface.Strand) :
    (I.mapColoredSurface G c).surface.heightFunction r = G.surface.heightFunction r := by
  funext u
  change ((I.mapColoredSurface G c).surface.coreCurve r u).2.2 = _
  rw [I.mapped_core c,comp_apply]
  exact (congrArg Prod.snd (I.depth_height_eq hor (G.surface.coreCurve r u)) : _ = (G.surface.coreCurve r u).2.2)

private theorem mapped_height_velocity (p : G.surface.CorePoint) :
    ((I.mapColoredSurface G c).surface.tangent (I.cutPoints c p)).2 = (G.surface.tangent p).2 := by
  rw [← (I.mapColoredSurface G c).surface.deriv_heightFunction,← G.surface.deriv_heightFunction]
  exact congrArg (fun f : ℝ → ℝ ↦ deriv f p.2.val) (I.mapped_height_function c hor p.1)

private theorem mapped_location_eq_iff (p q : G.surface.CorePoint) :
    (I.mapColoredSurface G c).surface.location (I.cutPoints c p) = (I.mapColoredSurface G c).surface.location (I.cutPoints c q) ↔
    G.surface.location p = G.surface.location q := by
  change picture ((I.mapColoredSurface G c).surface.coreCurve p.1 p.2.val) = picture ((I.mapColoredSurface G c).surface.coreCurve q.1 q.2.val) ↔ _
  rw [I.mapped_core c,I.mapped_core c]
  exact I.picture_eq_iff hor _ _

private theorem mapped_depth (p : G.surface.CorePoint) :
    (I.mapColoredSurface G c).surface.depthCoord (I.cutPoints c p) = G.surface.depthCoord p := by
  change ((I.mapColoredSurface G c).surface.coreCurve p.1 p.2.val).2.1 = _
  rw [I.mapped_core c,comp_apply]
  exact congrArg Prod.fst (I.depth_height_eq hor _)

private theorem mapped_overcrossing_iff (p q : G.surface.CorePoint) :
    (I.mapColoredSurface G c).surface.Overcrossing (I.cutPoints c p) (I.cutPoints c q) ↔ G.surface.Overcrossing p q := by
  simp only [RibbonSurface.Overcrossing,I.mapped_location_eq_iff c hor,I.mapped_depth c hor]

private theorem mapped_is_blackboard (P : SmoothPatch) (sl : P.support ⊆ slab) (hp : P.IsBlackboard) :
    (I.mapPatch P sl).IsBlackboard := by
  have normal (p : Space) : fderiv ℝ I.endpoint p (0,-1,0) = (0,-1,0) := by
    obtain ⟨f,_,hf⟩ := hor p.2.2
    let line (u : ℝ) : Space := (p.1,p.2.1-u,p.2.2)
    have dl : HasDerivAt line (0,-1,0) 0 := by
      convert! (hasDerivAt_const 0 p.1).prodMk (((hasDerivAt_const 0 p.2.1).sub
        (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 p.2.2)) using 1
      simp
    have d := (I.differentiable_endpoint (line 0)).hasFDerivAt.comp_hasDerivAt 0 dl
    rw [show line 0 = p by simp [line],
      show I.endpoint ∘ line = fun u ↦ (f p.1,p.2.1-u,p.2.2) from funext fun _ ↦ hf ..] at d
    simpa using d.unique ((hasDerivAt_const 0 (f p.1)).prodMk
      (((hasDerivAt_const 0 p.2.1).sub (hasDerivAt_id 0)).prodMk (hasDerivAt_const 0 p.2.2)))
  apply (SmoothPatch.isBlackboard_iff_positivelyOriented _).mpr
  have pos := I.mapPatch_positivelyOriented P sl (P.isBlackboard_iff_positivelyOriented.mp hp)
  exact (show I.mapField (fun _ ↦ (0,-1,0)) = fun _ ↦ (0,-1,0) from
    funext fun p ↦ normal (I.symm.endpoint p)) ▸ pos

omit hor

private def at_event_level (D : StandardProjection G) (z : ℝ) : Prop :=
  ∃ e : Event G, e.Occurs ∧ z ∈ Icc (e.lower D) (e.upper D)

section

variable (fixed : ∀ p : Space, (∃ e : Event G, e.Occurs ∧ p.2.2 ∈ Icc (e.lower D) (e.upper D)) → I.endpoint =ᶠ[𝓝 p] id)

include fixed

private theorem mapped_core_germ (p : G.surface.CorePoint) (hz : at_event_level D (G.surface.location p).2) :
    (I.mapColoredSurface G c).surface.projectedCore p.1 =ᶠ[𝓝 p.2.val] G.surface.projectedCore p.1 := by
  have eq := (fixed (G.surface.coreCurve p.1 p.2.val) hz).comp_tendsto
    (G.surface.contDiff_coreCurve p.1).continuous.continuousAt
  change picture ∘ (I.mapColoredSurface G c).surface.coreCurve p.1 =ᶠ[𝓝 p.2.val] _
  rw [I.mapped_core c]
  exact eq.mono fun _ h ↦ congrArg picture h

private theorem location_at_event (p : G.surface.CorePoint) (hz : at_event_level D (G.surface.location p).2) :
    (I.mapColoredSurface G c).surface.location (I.cutPoints c p) = G.surface.location p :=
  (I.mapped_core_germ c fixed p hz).self_of_nhds

private theorem tangent_at_event (p : G.surface.CorePoint) (hz : at_event_level D (G.surface.location p).2) :
    (I.mapColoredSurface G c).surface.tangent (I.cutPoints c p) = G.surface.tangent p :=
  (I.mapped_core_germ c fixed p hz).deriv_eq

omit fixed

private theorem critical_at_event_level (gen : D.IsGeneric) (p : G.surface.CorePoint)
    (hz : (G.surface.tangent p).2 = 0) : at_event_level D (G.surface.location p).2 := by
  obtain h|h := gen.critical_extremum p hz
  · exact ⟨.minimum p,h,le_rfl,le_rfl⟩
  · exact ⟨.maximum p,h,le_rfl,le_rfl⟩

private theorem crossing_at_event_level {p q : G.surface.CorePoint} (h : G.surface.Overcrossing p q) :
    at_event_level D (G.surface.location p).2 := ⟨.crossing p q,h,le_rfl,le_rfl⟩

include hor fixed in
private def cutProjection (gen : D.IsGeneric) : StandardProjection (I.mapColoredSurface G c) where
  frame := D.frame
  flat q := by
    change Fin G.surface.coupons at q
    have sl : (G.surface.coupon q).support ⊆ slab := fun p hp ↦ G.surface.in_slab _ (.inr (mem_iUnion.mpr ⟨q,hp⟩))
    have stay : EqOn I.endpoint id (G.surface.coupon q).support := fun p hp ↦
      (fixed p ⟨.coupon q,trivial,((D.flat q).1.subset hp).1.2⟩).self_of_nhds
    refine ⟨(I.mapPatch_support (G.surface.coupon q).toSmoothPatch sl).trans (stay.image_eq.trans ((image_id _).trans (D.flat q).1)),?_⟩
    intro e
    exact (I.mapPatch_base (G.surface.coupon q).toSmoothPatch sl e).trans (((stay.mono ((G.surface.coupon q).base_subset_support e)).image_eq).trans
      ((image_id _).trans ((D.flat q).2 e)))
  disjoint_frames := D.disjoint_frames
  band_blackboard b := I.mapped_is_blackboard hor _
    (fun _ hp ↦ G.surface.in_slab _ (.inl (.inl (mem_iUnion.mpr ⟨b,hp⟩)))) (D.band_blackboard b)
  annulus_blackboard a := I.mapped_is_blackboard hor _
    (fun _ hp ↦ G.surface.in_slab _ (.inl (.inr (mem_iUnion.mpr ⟨a,hp⟩)))) (D.annulus_blackboard a)
  coupon_blackboard q := I.mapped_is_blackboard hor _
    (fun _ hp ↦ G.surface.in_slab _ (.inr (mem_iUnion.mpr ⟨q,hp⟩))) (D.coupon_blackboard q)
  regular p := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    intro eq
    have hz := (I.mapped_height_velocity c hor p).symm.trans (congrArg Prod.snd eq)
    exact D.regular p ((I.tangent_at_event c fixed p (critical_at_event_level gen p hz)).symm.trans eq)
  separated_depth p q ne eq := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    obtain ⟨q,rfl⟩ := (I.cutPoints c).surjective q
    rw [I.mapped_depth c hor,I.mapped_depth c hor]
    exact D.separated_depth p q (fun h ↦ ne (congrArg _ h)) ((I.mapped_location_eq_iff c hor p q).mp eq)
  double_points p q r h eq := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    obtain ⟨q,rfl⟩ := (I.cutPoints c).surjective q
    obtain ⟨r,rfl⟩ := (I.cutPoints c).surjective r
    exact (D.double_points p q r ((I.mapped_overcrossing_iff c hor ..).mp h)
      ((I.mapped_location_eq_iff c hor ..).mp eq)).imp (congrArg _) (congrArg _)
  transverse p q h := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    obtain ⟨q,rfl⟩ := (I.cutPoints c).surjective q
    have src := (I.mapped_overcrossing_iff c hor ..).mp h
    have hz := crossing_at_event_level (D := D) src
    rw [I.tangent_at_event c fixed p hz,I.tangent_at_event c fixed q (src.1 ▸ hz)]
    exact D.transverse p q src
  interior_crossings p q h := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    obtain ⟨q,rfl⟩ := (I.cutPoints c).surjective q
    have ⟨hp,hq⟩ := D.interior_crossings p q ((I.mapped_overcrossing_iff c hor ..).mp h)
    constructor
    · obtain ⟨b|a,u⟩ := p <;> exact hp
    · obtain ⟨b|a,u⟩ := q <;> exact hq
  coupon_contacts p q := by
    change Fin G.surface.coupons at q
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    have height := congrFun (I.mapped_height_function c hor p.1) p.2.val
    change ((I.mapColoredSurface G c).surface.location (I.cutPoints c p)).2 = (G.surface.location p).2 at height
    have contact : (I.mapColoredSurface G c).surface.AttachedAt (I.cutPoints c p) q ↔ G.surface.AttachedAt p q := by
      obtain ⟨b|a,u⟩ := p <;> rfl
    rw [contact,← D.coupon_contacts p q]
    constructor
    · intro hp
      rwa [I.location_at_event c fixed p ⟨.coupon q,trivial,height ▸ hp.2⟩] at hp
    · intro hp
      rwa [I.location_at_event c fixed p ⟨.coupon q,trivial,hp.2⟩]

private def cutEvents : Event G ≃ Event (I.mapColoredSurface G c) where
  toFun
    | .crossing p q => .crossing (I.cutPoints c p) (I.cutPoints c q)
    | .minimum p => .minimum (I.cutPoints c p)
    | .maximum p => .maximum (I.cutPoints c p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((I.cutPoints c).symm p) ((I.cutPoints c).symm q)
    | .minimum p => .minimum ((I.cutPoints c).symm p)
    | .maximum p => .maximum ((I.cutPoints c).symm p)
    | .coupon q => .coupon q
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

include hor in
private theorem mapped_event_occurs (e : Event G) : (I.cutEvents c e).Occurs ↔ e.Occurs := by
  cases e with
  | crossing p q => exact I.mapped_overcrossing_iff c hor p q
  | coupon => rfl
  | minimum p =>
    change (I.mapColoredSurface G c).surface.InteriorParameter (I.cutPoints c p) ∧ IsLocalMin ((I.mapColoredSurface G c).surface.heightFunction p.1) p.2.val ↔ _
    rw [I.mapped_height_function c hor]
    obtain ⟨b|a,v⟩ := p <;> rfl
  | maximum p =>
    change (I.mapColoredSurface G c).surface.InteriorParameter (I.cutPoints c p) ∧ IsLocalMax ((I.mapColoredSurface G c).surface.heightFunction p.1) p.2.val ↔ _
    rw [I.mapped_height_function c hor]
    obtain ⟨b|a,v⟩ := p <;> rfl

variable (gen : D.IsGeneric)

include hor fixed in
private theorem mapped_event_lower (e : Event G) : (I.cutEvents c e).lower (I.cutProjection c hor fixed gen) = e.lower D := by
  cases e with
  | crossing p _ | minimum p | maximum p => exact congrFun (I.mapped_height_function c hor p.1) p.2.val
  | coupon => rfl

include hor fixed in
private theorem mapped_event_upper (e : Event G) : (I.cutEvents c e).upper (I.cutProjection c hor fixed gen) = e.upper D := by
  cases e with
  | crossing p _ | minimum p | maximum p => exact congrFun (I.mapped_height_function c hor p.1) p.2.val
  | coupon => rfl

include hor fixed in
private theorem mapped_is_generic : (I.cutProjection c hor fixed gen).IsGeneric where
  finite := (gen.finite.image (I.cutEvents c)).subset (by
    intro f hf
    obtain ⟨e,rfl⟩ := (I.cutEvents c).surjective f
    exact ⟨e,(I.mapped_event_occurs c hor e).mp hf,rfl⟩)
  isolated e f he hf ne := by
    obtain ⟨e,rfl⟩ := (I.cutEvents c).surjective e
    obtain ⟨f,rfl⟩ := (I.cutEvents c).surjective f
    simp only [I.mapped_event_upper,I.mapped_event_lower]
    exact gen.isolated e f ((I.mapped_event_occurs c hor e).mp he) ((I.mapped_event_occurs c hor f).mp hf)
      (fun eq ↦ ne (congrArg _ eq))
  critical_extremum p hz := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    rw [I.mapped_height_velocity c hor] at hz
    exact (gen.critical_extremum p hz).imp ((I.mapped_event_occurs c hor (.minimum p)).mpr)
      ((I.mapped_event_occurs c hor (.maximum p)).mpr)
  min_nondegenerate p h := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    change 0 < deriv (deriv ((I.mapColoredSurface G c).surface.heightFunction p.1)) p.2.val
    rw [I.mapped_height_function c hor]
    exact gen.min_nondegenerate p ((I.mapped_event_occurs c hor (.minimum p)).mp h)
  max_nondegenerate p h := by
    obtain ⟨p,rfl⟩ := (I.cutPoints c).surjective p
    change deriv (deriv ((I.mapColoredSurface G c).surface.heightFunction p.1)) p.2.val < 0
    rw [I.mapped_height_function c hor]
    exact gen.max_nondegenerate p ((I.mapped_event_occurs c hor (.maximum p)).mp h)

private def cutFeature : LocalFeature G → LocalFeature (I.mapColoredSurface G c)
  | .crossing p q h hp hq => .crossing (I.cutPoints c p) (I.cutPoints c q)
      ((I.mapped_overcrossing_iff c hor p q).mpr h) (by rw [I.mapped_height_velocity c hor]; exact hp)
      (by rw [I.mapped_height_velocity c hor]; exact hq)
  | .minimum p h => .minimum _ ((I.mapped_event_occurs c hor (.minimum p)).mpr h)
  | .maximum p h => .maximum _ ((I.mapped_event_occurs c hor (.maximum p)).mpr h)
  | .coupon q => .coupon q

include hor in
private theorem cutFeature_event (f : LocalFeature G) :
    (I.cutFeature c hor f).event = I.cutEvents c f.event := by cases f <;> rfl

include hor in
private theorem mapped_regular_color (p : G.surface.CorePoint) (a b) :
    regularColor (I.mapColoredSurface G c) (I.cutPoints c p) a = regularColor G p b := by
  unfold regularColor
  rw [I.mapped_height_velocity c hor]
  obtain ⟨j|i,u⟩ := p <;> rfl

include hor fixed in
private theorem cutFeature_read (f : LocalFeature G) : (I.cutFeature c hor f).read = f.read := by
  cases f with
  | coupon => rfl
  | minimum p h | maximum p h =>
    dsimp only [cutFeature,LocalFeature.read]
    have hz : at_event_level D (G.surface.location p).2 := ⟨_,h,le_rfl,le_rfl⟩
    rw [I.tangent_at_event c fixed p hz]
    obtain ⟨b|a,v⟩ := p <;> rfl
  | crossing p q h hp hq =>
    dsimp only [cutFeature,LocalFeature.read]
    erw [I.mapped_regular_color c hor p _ hp,I.mapped_regular_color c hor q _ hq]
    have hz := crossing_at_event_level (D := D) h
    simp only [I.tangent_at_event c fixed p hz,I.tangent_at_event c fixed q (h.1 ▸ hz)]

include hor fixed in
private theorem mapped_event_sides (e : Event G) (he : e.Occurs) :
    (I.cutEvents c e).left (I.cutProjection c hor fixed gen) = e.left D ∧ (I.cutEvents c e).right (I.cutProjection c hor fixed gen) = e.right D := by
  cases e with
  | coupon => exact ⟨rfl,rfl⟩
  | crossing p q | minimum p | maximum p =>
    have hz : at_event_level D (G.surface.location p).2 := ⟨_,he,le_rfl,le_rfl⟩
    have eq := congrArg Prod.fst (I.location_at_event c fixed p hz)
    exact ⟨eq,eq⟩

/-- Increasing horizontal motion supported away from every event interval carries a
complete slicing to the moved surface with the same literal word. -/
theorem exists_slicing_of_horizontal (d : D.SlicedProjection)
    (horizontal : ∀ z : ℝ, ∃ f : ℝ → ℝ, StrictMono f ∧ ∀ x y, I.endpoint (x,y,z) = (f x,y,z))
    (stationary : ∀ (e : Event G), e.Occurs → ∀ p : Space, p.2.2 ∈ Icc (e.lower D) (e.upper D) →
      I.endpoint =ᶠ[𝓝 p] id) :
    ∃ (E : StandardProjection (I.mapColoredSurface G c)) (n : E.SlicedProjection),
      n.readWord = d.readWord ∧ n.eventExtents = d.eventExtents := by
  have fix (p : Space) (hz : at_event_level D p.2.2) : I.endpoint =ᶠ[𝓝 p] id := by
    obtain ⟨e,he,h⟩ := hz
    exact stationary e he p h
  let E := I.cutProjection c horizontal fix d.generic
  obtain ⟨v,_,word⟩ := d.exists_slicing_of_event_equiv (I.mapped_is_generic c horizontal fix d.generic)
    (I.cutPoints c) (I.cutEvents c) (I.cutFeature c horizontal) (I.mapped_event_occurs c horizontal)
    (fun e ↦ ⟨I.mapped_event_lower c horizontal fix d.generic e,I.mapped_event_upper c horizontal fix d.generic e⟩)
    (I.mapped_event_sides c horizontal fix d.generic)
    (fun f ↦ ⟨I.cutFeature_event c horizontal f,I.cutFeature_read c horizontal fix f⟩)
    (fun p ↦ congrFun (I.mapped_height_function c horizontal p.1) p.2.val)
    (fun e he p hz ↦ I.location_at_event c fix p ⟨e,he,hz⟩)
    (I.mapped_height_velocity c horizontal) (I.mapped_regular_color c horizontal)
  exact ⟨E,v,word,d.eventExtents_eq_of_event_equiv v (I.cutEvents c) (I.mapped_event_occurs c horizontal)
    (fun e ↦ ⟨I.mapped_event_lower c horizontal fix d.generic e,I.mapped_event_upper c horizontal fix d.generic e⟩)⟩

end

end AmbientIsotopy

end Turaev94.RibbonGraphs
