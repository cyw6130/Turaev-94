/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection

/-!
# Reading a diagram with one singular level

A single isolated event and empty neighboring cuts give a sliced projection.
The boundary equalities account for the two empty horizontal contexts in the read word.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t a b a' b' : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {D : StandardProjection G}

namespace Slices

/-- Transport the two cut lists without changing a slice or its events. -/
def castBoundary (ha : a = a') (hb : b = b') (S : Slices D a b) : Slices D a' b' :=
  ha ▸ hb ▸ S

@[simp]
theorem events_castBoundary (ha : a = a') (hb : b = b') (S : Slices D a b) :
    (S.castBoundary ha hb).events = S.events := by
  subst a' b'
  rfl

theorem readWord_castBoundary (ha : a = a') (hb : b = b') (S : Slices D a b) :
    (S.castBoundary ha hb).readWord = S.readWord.castBoundary ha hb := by
  subst a' b'
  rfl

end Slices

/-- An empty ordered cut in a region disjoint from the horizontal fiber. -/
def CutContext.empty {z : ℝ} {R : Set ℝ}
    (h : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      (G.surface.location p).1 ∉ R) : CutContext G z R where
  points := []
  complete p := ⟨fun he ↦ (List.not_mem_nil he).elim, fun he ↦ (h p he.1 he.2).elim⟩
  ordered := .nil
  regular _ he := (List.not_mem_nil he).elim

/-- Form the slice of an elementary piece having no strands on either side of its event. -/
noncomputable def HorizontalSlice.ofFeature (D : StandardProjection G) (F : LocalFeature G)
    (h : ∀ p : G.surface.CorePoint,
      (G.surface.location p).2 = (F.event.lower D + F.event.upper D) / 2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D)) : HorizontalSlice D where
  feature := F
  leftContext := .empty fun p hp ↦ (h p hp).1.not_gt
  rightContext := .empty fun p hp ↦ (h p hp).2.not_gt

private theorem equiv_cast {mode : Bool} {v w : RibbonWord a b} (ha : a = a') (hb : b = b')
    (h : WordEquiv mode v w) :
    WordEquiv mode (v.castBoundary ha hb) (w.castBoundary ha hb) := by
  subst a' b'
  exact h

private theorem units {mode : Bool} (w : RibbonWord a b) :
    WordEquiv mode (((((RibbonWord.id []).tensor w).tensor (.id [])).comp (.id _)).castBoundary
      (List.append_nil _) (List.append_nil _)) w := by
  exact .trans (equiv_cast _ _ (.compId _)) (.trans (.tensorUnitRight _) (.tensorUnitLeft _))

/-- A complete one-event slicing with its external boundary identified. -/
noncomputable def SlicedProjection.single (hg : D.IsGeneric) (S : HorizontalSlice D)
    (ha : S.bottom = s) (hb : S.top = t) (onlyEvent : ∀ e : Event G, e.Occurs → e = S.feature.event) :
    SlicedProjection D where
  generic := hg
  slices := (Slices.step S (.vertical S.top)).castBoundary ha hb
  complete e := by
    simp only [Slices.events_castBoundary, Slices.events, List.mem_singleton]
    exact ⟨fun h ↦ h ▸ S.feature.occurs, onlyEvent e⟩
  ordered := by
    rw [Slices.events_castBoundary]
    exact List.pairwise_singleton _ _

/-- Reading one event in empty contexts gives the local word up to the monoidal unit laws. -/
theorem SlicedProjection.single_readWord {mode : Bool} (hg : D.IsGeneric) (F : LocalFeature G)
    (hctx : ∀ p : G.surface.CorePoint,
      (G.surface.location p).2 = (F.event.lower D + F.event.upper D) / 2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (ha : F.read.1 = s) (hb : F.read.2.1 = t)
    (onlyEvent : ∀ e : Event G, e.Occurs → e = F.event) :
    WordEquiv mode ((single hg (.ofFeature D F hctx)
      ((List.append_nil _).trans ha) ((List.append_nil _).trans hb) onlyEvent).readWord)
      (F.read.2.2.castBoundary ha hb) := by
  let S := HorizontalSlice.ofFeature D F hctx
  change WordEquiv mode ((Slices.step S (.vertical S.top)).castBoundary
    ((List.append_nil _).trans ha) ((List.append_nil _).trans hb)).readWord _
  erw [Slices.readWord_castBoundary ((List.append_nil _).trans ha) ((List.append_nil _).trans hb)
    (Slices.step S (.vertical S.top))]
  have trans_cast {a b a₁ b₁ a₂ b₂ : List (SignedColor C)} (w : RibbonWord a b)
      (h₁ : a = a₁) (h₂ : b = b₁) (h₃ : a₁ = a₂) (h₄ : b₁ = b₂) :
      (w.castBoundary h₁ h₂).castBoundary h₃ h₄ =
        w.castBoundary (h₁.trans h₃) (h₂.trans h₄) := by
    subst a₁ b₁ a₂ b₂
    rfl
  have h := equiv_cast ha hb (units (mode := mode) F.read.2.2)
  rw [trans_cast] at h
  exact h

/-- A diagram whose sole feature reads exactly the prescribed word, including both boundaries. -/
noncomputable def SlicedProjection.ofSingleRead (hg : D.IsGeneric) (F : LocalFeature G)
    (hctx : ∀ p : G.surface.CorePoint,
      (G.surface.location p).2 = (F.event.lower D + F.event.upper D) / 2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (onlyEvent : ∀ e : Event G, e.Occurs → e = F.event)
    (w : RibbonWord s t) (he : F.read = ⟨s,t,w⟩) : SlicedProjection D :=
  .single hg (.ofFeature D F hctx)
    ((List.append_nil _).trans (congrArg Sigma.fst he))
    ((List.append_nil _).trans (congrArg (fun v ↦ v.2.1) he)) onlyEvent

theorem SlicedProjection.ofSingleRead_readWord (mode : Bool) (hg : D.IsGeneric) (F : LocalFeature G)
    (hctx : ∀ p : G.surface.CorePoint,
      (G.surface.location p).2 = (F.event.lower D + F.event.upper D) / 2 →
      (G.surface.location p).1 ∈ Icc (F.event.left D) (F.event.right D))
    (onlyEvent : ∀ e : Event G, e.Occurs → e = F.event)
    (w : RibbonWord s t) (he : F.read = ⟨s,t,w⟩) :
    WordEquiv mode (ofSingleRead hg F hctx onlyEvent w he).readWord w := by
  have cast_read {r : (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b}
      (eq : r = ⟨s, t, w⟩) : r.2.2.castBoundary (congrArg Sigma.fst eq)
        (congrArg (fun v ↦ v.2.1) eq) = w := by
    subst r
    rfl
  have h := single_readWord (mode := mode) hg F hctx (congrArg Sigma.fst he)
    (congrArg (fun v ↦ v.2.1) he) onlyEvent
  rw [cast_read he] at h
  exact h

end Turaev94.RibbonGraphs.StandardProjection
