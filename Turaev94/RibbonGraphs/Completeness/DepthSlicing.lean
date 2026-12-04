/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.DepthEvents
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Invariance of the complete sliced word under depth translation

A displacement depending only on the picture coordinates gives a bijection on
all events and transports each typed slice. At every standard endpoint the
original event list is complete and ordered, so uniqueness of slicing identifies
the actual read words, including the colors of coupons and annuli.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.DepthTranslation

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (b : DepthTranslation) {G : ColoredRibbonSurface C s t}
variable {D : StandardProjection G} (E : StandardProjection (b.lift G))

def contextAt {z w : ℝ} {P Q : Set ℝ} (L : CutContext G z P) (hw : w = z)
    (hQ : Q = P) : CutContext (b.lift G) w Q :=
  hw ▸ hQ ▸ b.mapContext G L

private theorem contextAt_colors {z w : ℝ} {P Q : Set ℝ} (L : CutContext G z P)
    (hw : w = z) (hQ : Q = P) : (contextAt b L hw hQ).colors = L.colors := by
  subst w Q
  exact b.mapContext_colors G L

/-- Carry a complete single-event slice to the translated lift. -/
def mapSlice (S : HorizontalSlice D) : HorizontalSlice E := by
  let f := b.mapFeature G S.feature
  have he : f.event = b.eventEquiv G S.feature.event := b.mapFeature_event G S.feature
  have hz : (f.event.lower E + f.event.upper E)/2 =
      (S.feature.event.lower D + S.feature.event.upper D)/2 := by
    rw [he,b.event_lower G D E,b.event_upper G D E]
  exact ⟨f, contextAt b S.leftContext hz (by rw [he,b.event_left G D E]),
    contextAt b S.rightContext hz (by rw [he,b.event_right G D E])⟩

theorem mapSlice_event (S : HorizontalSlice D) :
    (b.mapSlice E S).feature.event = b.eventEquiv G S.feature.event := b.mapFeature_event G S.feature

private abbrev TypedWord := (a : List (SignedColor C)) × (v : List (SignedColor C)) × RibbonWord a v

private def withContexts (l r : List (SignedColor C)) (f : TypedWord (C := C)) :
    TypedWord (C := C) := ⟨_,_,((RibbonWord.id l).tensor f.2.2).tensor (.id r)⟩

theorem mapSlice_word (S : HorizontalSlice D) :
    let T := b.mapSlice E S
    (⟨T.bottom,T.top,T.word⟩ : (a : List (SignedColor C)) ×
      (v : List (SignedColor C)) × RibbonWord a v) = ⟨S.bottom,S.top,S.word⟩ := by
  change withContexts (b.mapSlice E S).leftContext.colors (b.mapSlice E S).rightContext.colors
      (b.mapFeature G S.feature).read = withContexts _ _ _
  dsimp only [mapSlice]
  simp only [contextAt_colors,b.mapFeature_read]

private theorem attach_rest (T : HorizontalSlice E) (w : TypedWord (C := C))
    (he : (⟨T.bottom,T.top,T.word⟩ : TypedWord (C := C)) = w) {v}
    (rest : Slices E w.2.1 v) : ∃ R : Slices E w.1 v,
      R.events = T.feature.event :: rest.events ∧ R.readWord = w.2.2.comp rest.readWord := by
  subst w
  exact ⟨.step T rest,rfl,rfl⟩

theorem exists_slices {a v} (S : Slices D a v) : ∃ T : Slices E a v,
    T.events = S.events.map (b.eventEquiv G) ∧ T.readWord = S.readWord := by
  induction S with
  | vertical x => exact ⟨.vertical x,rfl,rfl⟩
  | step L tail ih =>
    obtain ⟨T,ht,hw⟩ := ih
    obtain ⟨R,hr,hrw⟩ := attach_rest b E (b.mapSlice E L) _ (b.mapSlice_word E L) T
    exact ⟨R,hr.trans (by rw [b.mapSlice_event,ht]; rfl),
      hrw.trans (by rw [hw]; rfl)⟩

/-- Full word invariance for arbitrary sliced graph endpoints of a depth translation. -/
theorem readWord_eq (d : D.SlicedProjection) (e : E.SlicedProjection) :
    d.readWord = e.readWord := by
  obtain ⟨T,he,hw⟩ := b.exists_slices E d.slices
  have complete (f : Event (b.lift G)) : f ∈ T.events ↔ f.Occurs := by
    obtain ⟨f,rfl⟩ := (b.eventEquiv G).surjective f
    rw [he,List.mem_map_of_injective (b.eventEquiv G).injective,d.complete,b.event_occurs]
  have ordered : T.events.Pairwise (fun f g ↦ f.upper E < g.lower E) := by
    rw [he]
    exact d.ordered.map _ (fun f g h ↦ by rw [b.event_lower G D E,b.event_upper G D E]; exact h)
  let moved : E.SlicedProjection := ⟨e.generic,T,complete,ordered⟩
  exact hw.symm.trans (moved.readWord_eq e)

/-- Both conclusions of completeness hold along a depth translation, for either move system. -/
theorem realization_eq_and_wordEquiv (mode : Bool) (d : D.SlicedProjection) (e : E.SlicedProjection) :
    d.realization = e.realization ∧ WordEquiv mode d.readWord e.readWord :=
  ⟨b.isotopy.realization_eq_mapColoredSurface G b.collared d e,
   b.readWord_eq E d e ▸ WordEquiv.refl _⟩

end

end Turaev94.RibbonGraphs.DepthTranslation
