/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CutFlattening
public import Turaev94.RibbonGraphs.Completeness.DepthSlicing

/-!
# Sliced representatives after flattening a regular cut

A depth translation supported away from the coupon frames preserves standard
position and genericity. At an event-free interior height it gives a sliced
representative with planar ribbon germs along the fiber, the same word, and
the same geometric realization.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection
open scoped Topology ContDiff

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

namespace DepthTranslation

variable (b : DepthTranslation)

theorem realizes_frame_of_offset_eq_zero {q : Fin G.surface.coupons}
    (h : ∀ y ∈ (D.frame q).rectangle, b.offset y = 0) :
    (D.frame q).Realizes ((b.lift G).surface.coupon q) := by
  let P := G.surface.coupon q
  have slabP : P.support ⊆ slab := fun p hp ↦ G.surface.in_slab p (.inr (mem_iUnion.mpr ⟨q, hp⟩))
  have same {p : Space} (hp : p ∈ P.support) : b.isotopy.endpoint p = p := by
    have mem := (D.flat q).1.subset hp
    change (p.1, p.2.1 + 1 * b.offset (picture p), p.2.2) = p
    rw [h _ mem.1, mul_zero, add_zero]
  constructor
  · exact (b.isotopy.mapPatch_support P.toSmoothPatch slabP).trans
      ((image_congr (fun _ hp ↦ same hp)).trans ((image_id P.support).trans (D.flat q).1))
  · intro e
    exact (b.isotopy.mapPatch_base P.toSmoothPatch slabP e).trans
      ((image_congr (fun _ hp ↦ same (P.base_subset_support e hp))).trans
        ((image_id (P.base e)).trans ((D.flat q).2 e)))

/-- The displaced surface stays in standard position when every coupon frame is fixed. -/
def projectionOfFixedFrames (D : StandardProjection G)
    (h : ∀ q y, y ∈ (D.frame q).rectangle → b.offset y = 0) : StandardProjection (b.lift G) where
  frame := D.frame
  flat q := b.realizes_frame_of_offset_eq_zero (h q)
  disjoint_frames := D.disjoint_frames
  band_blackboard i := (D.band_blackboard i).of_picture_eq rfl
  annulus_blackboard i := (D.annulus_blackboard i).of_picture_eq rfl
  coupon_blackboard q := (D.coupon_blackboard q).of_picture_eq rfl
  regular p := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    rw [b.tangent]
    exact D.regular p
  separated_depth p q ne eq := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    obtain ⟨q, rfl⟩ := (b.pointEquiv G).surjective q
    rw [b.location, b.location] at eq
    rw [b.depthCoord, b.depthCoord, eq, ne_eq, add_right_cancel_iff]
    exact D.separated_depth p q (fun h ↦ ne (congrArg _ h)) eq
  double_points p q r hc hr := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    obtain ⟨q, rfl⟩ := (b.pointEquiv G).surjective q
    obtain ⟨r, rfl⟩ := (b.pointEquiv G).surjective r
    rw [b.location, b.location] at hr
    exact (D.double_points p q r ((b.overcrossing G p q).mp hc) hr).imp (congrArg _) (congrArg _)
  transverse p q hc := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    obtain ⟨q, rfl⟩ := (b.pointEquiv G).surjective q
    rw [b.tangent, b.tangent]
    exact D.transverse p q ((b.overcrossing G p q).mp hc)
  interior_crossings p q hc := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    obtain ⟨q, rfl⟩ := (b.pointEquiv G).surjective q
    rw [b.interiorParameter, b.interiorParameter]
    exact D.interior_crossings p q ((b.overcrossing G p q).mp hc)
  coupon_contacts p q := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    rw [b.location]
    obtain ⟨i | a, v⟩ := p <;> exact D.coupon_contacts _ q

variable (E : StandardProjection (b.lift G))

theorem isGeneric_lift (h : D.IsGeneric) : E.IsGeneric where
  finite := by
    apply (h.finite.image (b.eventEquiv G)).subset
    intro e he
    obtain ⟨e, rfl⟩ := (b.eventEquiv G).surjective e
    exact ⟨e, (b.event_occurs G e).mp he, rfl⟩
  isolated e f he hf ne := by
    obtain ⟨e, rfl⟩ := (b.eventEquiv G).surjective e
    obtain ⟨f, rfl⟩ := (b.eventEquiv G).surjective f
    simp only [b.event_lower G D E, b.event_upper G D E]
    exact h.isolated e f ((b.event_occurs G e).mp he) ((b.event_occurs G f).mp hf)
      (fun eq ↦ ne (congrArg _ eq))
  critical_extremum p hc := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    rw [b.tangent] at hc
    exact (h.critical_extremum p hc).imp ((b.event_occurs G (.minimum p)).mpr)
      ((b.event_occurs G (.maximum p)).mpr)
  min_nondegenerate p hm := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    change 0 < deriv (deriv ((b.lift G).surface.heightFunction p.1)) p.2.val
    rw [b.heightFunction]
    exact h.min_nondegenerate p ((b.event_occurs G (.minimum p)).mp hm)
  max_nondegenerate p hm := by
    obtain ⟨p, rfl⟩ := (b.pointEquiv G).surjective p
    change deriv (deriv ((b.lift G).surface.heightFunction p.1)) p.2.val < 0
    rw [b.heightFunction]
    exact h.max_nondegenerate p ((b.event_occurs G (.maximum p)).mp hm)

/-- A complete slicing exists on the translated projection and reads exactly the original word. -/
theorem exists_slicedLift (d : D.SlicedProjection) :
    ∃ e : E.SlicedProjection, d.realization = e.realization ∧ d.readWord = e.readWord := by
  obtain ⟨T, events, word⟩ := b.exists_slices E d.slices
  have complete (a : Event (b.lift G)) : a ∈ T.events ↔ a.Occurs := by
    obtain ⟨a, rfl⟩ := (b.eventEquiv G).surjective a
    rw [events, List.mem_map_of_injective (b.eventEquiv G).injective, d.complete, b.event_occurs]
  have ordered : T.events.Pairwise (fun a c ↦ a.upper E < c.lower E) := by
    rw [events]
    exact d.ordered.map _ (fun a c lt ↦ by rw [b.event_upper G D E, b.event_lower G D E]; exact lt)
  exact ⟨⟨b.isGeneric_lift E d.generic, T, complete, ordered⟩,
    (b.isotopy.ambientIsotopic_mapColoredSurface G b.collared).isotopyClass_eq, word.symm⟩

end DepthTranslation

/-- Simultaneous flattening on a regular cut through a sliced representative, fixing every
coupon and preserving the literal read word. -/
theorem StandardProjection.SlicedProjection.exists_slicedLift_flat_at_cut (d : D.SlicedProjection)
    {z : ℝ} (hz : z ∈ Ioo 0 1)
    (regular : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D)) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (e : E.SlicedProjection),
      d.realization = e.realization ∧ d.readWord = e.readWord ∧
      ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
        ∀ᶠ q in 𝓝 (G.surface.chartParameter p),
          (b.isotopy.endpoint ((G.surface.strandPatch p.1).param q)).2.1 = 0 := by
  let frames := ⋃ q, (D.frame q).rectangle
  have closed : IsClosed frames :=
    isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc.prod isClosed_Icc
  have avoid (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = z) :
      framesᶜ ∈ 𝓝 (G.surface.location p) := by
    apply closed.isOpen_compl.mem_nhds
    rintro mem
    obtain ⟨q, hit⟩ := mem_iUnion.mp mem
    exact regular (.coupon q) trivial (hp ▸ hit.2)
  obtain ⟨b, support, flat⟩ := d.generic.exists_flattening_at_cut hz regular avoid
  have fixed (q) (y) (hy : y ∈ (D.frame q).rectangle) : b.offset y = 0 :=
    image_eq_zero_of_notMem_tsupport fun mem ↦ support mem (mem_iUnion.mpr ⟨q, hy⟩)
  let E := b.projectionOfFixedFrames D fixed
  obtain ⟨e, he, word⟩ := b.exists_slicedLift E d
  exact ⟨b, E, e, he, word, flat⟩

end

end Turaev94.RibbonGraphs
