/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.NarrowedSurface
import Turaev94.RibbonGraphs.RealizationProofs.SlicedReading
import Turaev94.RibbonGraphs.RealizationProofs.SlicedCuts

/-!
# Complete slicings on narrowed ribbons

Narrowing fixes all parameterized cores. Thus each cut uses the very same
list of parameters, including the neighboring strands of a coupon.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.WidthContraction

open Set CategoryTheory StandardProjection

noncomputable section

variable (W : WidthContraction) (τ : ℝ)
  {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- Candidate events with the original core parameters and coupon numbers. -/
def events : Event G ≃ Event (W.graph τ G) where
  toFun
    | .crossing p q => .crossing (W.points τ G p) (W.points τ G q)
    | .minimum p => .minimum (W.points τ G p)
    | .maximum p => .maximum (W.points τ G p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((W.points τ G).symm p) ((W.points τ G).symm q)
    | .minimum p => .minimum ((W.points τ G).symm p)
    | .maximum p => .maximum ((W.points τ G).symm p)
    | .coupon q => .coupon q
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

theorem event_occurs (e : Event G) : (W.events τ G e).Occurs ↔ e.Occurs := by
  cases e with
  | crossing p q => exact W.overcrossing τ G p q
  | coupon => rfl
  | minimum p | maximum p =>
    apply and_congr (W.interior τ G p)
    dsimp only [events,Equiv.coe_fn_mk,points]
    rw [W.heightFunction]

variable (D : StandardProjection G)

theorem event_lower (e : Event G) :
    (W.events τ G e).lower (W.projection τ G D) = e.lower D := by
  cases e <;> first | rfl | exact congrArg Prod.snd (W.location τ G _)

theorem event_upper (e : Event G) :
    (W.events τ G e).upper (W.projection τ G D) = e.upper D := by
  cases e <;> first | rfl | exact congrArg Prod.snd (W.location τ G _)

theorem event_left (e : Event G) :
    (W.events τ G e).left (W.projection τ G D) = e.left D := by
  cases e <;> first | rfl | exact congrArg Prod.fst (W.location τ G _)

theorem event_right (e : Event G) :
    (W.events τ G e).right (W.projection τ G D) = e.right D := by
  cases e <;> first | rfl | exact congrArg Prod.fst (W.location τ G _)

theorem generic (h : D.IsGeneric) : (W.projection τ G D).IsGeneric where
  finite := (h.finite.image (W.events τ G)).subset (by
    intro a ha
    obtain ⟨e,rfl⟩ := (W.events τ G).surjective a
    exact ⟨e,(W.event_occurs τ G e).mp ha,rfl⟩)
  isolated e f he hf ne := by
    obtain ⟨e,rfl⟩ := (W.events τ G).surjective e
    obtain ⟨f,rfl⟩ := (W.events τ G).surjective f
    simpa only [W.event_upper,W.event_lower] using h.isolated e f
      ((W.event_occurs τ G e).mp he) ((W.event_occurs τ G f).mp hf) (fun eq ↦ ne (congrArg _ eq))
  critical_extremum p hz := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    rw [W.tangent] at hz
    exact (h.critical_extremum p hz).imp ((W.event_occurs τ G (.minimum p)).mpr)
      ((W.event_occurs τ G (.maximum p)).mpr)
  min_nondegenerate p hp := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    dsimp only [points,Equiv.coe_fn_mk]
    rw [W.heightFunction]
    exact h.min_nondegenerate p ((W.event_occurs τ G (.minimum p)).mp hp)
  max_nondegenerate p hp := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    dsimp only [points,Equiv.coe_fn_mk]
    rw [W.heightFunction]
    exact h.max_nondegenerate p ((W.event_occurs τ G (.maximum p)).mp hp)

private def cut {z : ℝ} {A : Set ℝ} (L : CutContext G z A) : CutContext (W.graph τ G) z A where
  points := L.points.map (W.points τ G)
  complete p := by
    obtain ⟨p,rfl⟩ := (W.points τ G).surjective p
    rw [W.location,List.mem_map_of_injective (W.points τ G).injective]
    exact L.complete p
  ordered := L.ordered.map _ (fun p q h ↦ by rw [W.location,W.location]; exact h)
  regular p hp := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [W.tangent]
    exact L.regular q hq

private theorem cut_colors {z : ℝ} {A : Set ℝ} (L : CutContext G z A) : (W.cut τ G L).colors = L.colors := by
  simp only [CutContext.colors_eq_map,cut,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,W.tangent]
  obtain ⟨b|a,v⟩ := p <;> rfl

private def feature : LocalFeature G → LocalFeature (W.graph τ G)
  | .crossing p q h hp hq => .crossing (W.points τ G p) (W.points τ G q) ((W.overcrossing τ G p q).mpr h)
      (by rw [W.tangent]; exact hp) (by rw [W.tangent]; exact hq)
  | .minimum p h => .minimum (W.points τ G p) ((W.event_occurs τ G (.minimum p)).mpr h)
  | .maximum p h => .maximum (W.points τ G p) ((W.event_occurs τ G (.maximum p)).mpr h)
  | .coupon q => .coupon q

private theorem feature_event (f : LocalFeature G) : (W.feature τ G f).event = W.events τ G f.event := by
  cases f <;> rfl

private theorem feature_read (f : LocalFeature G) : (W.feature τ G f).read = f.read := by
  cases f with
  | coupon => rfl
  | minimum p h | maximum p h =>
    dsimp only [feature,LocalFeature.read]
    rw [W.tangent]
    obtain ⟨b | a,v⟩ := p <;> rfl
  | crossing p q h hp hq =>
    dsimp only [feature, LocalFeature.read]
    have reg (r : G.surface.CorePoint) (u v) :
        regularColor (W.graph τ G) (W.points τ G r) u = regularColor G r v := by
      unfold regularColor
      rw [W.tangent]
      obtain ⟨b|a,v⟩ := r <;> rfl
    erw [reg p _ hp,reg q _ hq]
    simp only [W.tangent]

private def castCut {H : ColoredRibbonSurface C s t} {a b : ℝ} {A B : Set ℝ}
    (z : a = b) (side : A = B) (L : CutContext H a A) : CutContext H b B := z ▸ side ▸ L

private theorem castCut_colors {H : ColoredRibbonSurface C s t} {a b : ℝ} {A B : Set ℝ}
    (z : a = b) (side : A = B) (L : CutContext H a A) : (castCut z side L).colors = L.colors := by
  subst b B
  rfl

private def slice (S : HorizontalSlice D) : HorizontalSlice (W.projection τ G D) where
  feature := W.feature τ G S.feature
  leftContext := castCut (by rw [W.feature_event,W.event_lower,W.event_upper])
    (by rw [W.feature_event,W.event_left]) (W.cut τ G S.leftContext)
  rightContext := castCut (by rw [W.feature_event,W.event_lower,W.event_upper])
    (by rw [W.feature_event,W.event_right]) (W.cut τ G S.rightContext)

private theorem exists_slices {a b : List (SignedColor C)} (d : Slices D a b) :
    ∃ n : Slices (W.projection τ G D) a b, n.events = d.events.map (W.events τ G) ∧
      n.readWord = d.readWord := by
  induction d with
  | vertical => exact ⟨.vertical _,rfl,rfl⟩
  | step S rest ih =>
    obtain ⟨n,he,hw⟩ := ih
    obtain ⟨a,ea,wa⟩ := Slices.exists_step_read (W.slice τ G D S) _ _ S.feature.read.2.2
      ((castCut_colors ..).trans (W.cut_colors τ G S.leftContext))
      ((castCut_colors ..).trans (W.cut_colors τ G S.rightContext)) (W.feature_read τ G S.feature) n
    exact ⟨a, ea.trans (congrArg₂ List.cons (W.feature_event τ G _) he),wa.trans (congrArg S.word.comp hw)⟩

/-- Every complete slicing induces a complete slicing of the actual narrowed colored
surface, with its event parameters and literal read word preserved. -/
theorem exists_slicing (d : D.SlicedProjection) :
    ∃ n : (W.projection τ G D).SlicedProjection, n.slices.events = d.slices.events.map (W.events τ G) ∧
      n.readWord = d.readWord := by
  obtain ⟨a,he,hw⟩ := W.exists_slices τ G D d.slices
  refine ⟨⟨W.generic τ G D d.generic,a,?_,?_⟩,he,hw⟩
  · intro e
    obtain ⟨e,rfl⟩ := (W.events τ G).surjective e
    rw [he,List.mem_map_of_injective (W.events τ G).injective,d.complete,W.event_occurs]
  · rw [he,List.pairwise_map]
    exact d.ordered.imp fun {e f} h ↦ by simpa only [W.event_upper,W.event_lower] using h

end

end Turaev94.RibbonGraphs.WidthContraction
