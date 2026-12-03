/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightEvents
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedCuts
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedReading

/-!
# Reading a complete slicing after a change of height

A positive change of height preserves each ordinary color and the comparison
of the two slopes at a crossing. If it preserves the midpoint of each coupon
interval, the transported central fibers give the same complete sliced word.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift.Deformation

open Set CategoryTheory StandardProjection

noncomputable section

variable (I : Deformation)
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

private theorem sign (p : G.surface.CorePoint) :
    (0 < (I.graph G).surface.direction ((I.points G p).1) * ((I.graph G).surface.tangent (I.points G p)).2) ↔
      0 < G.surface.direction p.1 * (G.surface.tangent p).2 := by
  rw [I.tangent]
  have hdir : (I.graph G).surface.direction ((I.points G p).1) = G.surface.direction p.1 := by
    obtain ⟨b|a,t⟩ := p <;> rfl
  rw [hdir]
  dsimp only
  rw [mul_left_comm,mul_pos_iff_of_pos_left (I.speed _)]

private theorem color (p : G.surface.CorePoint) : StandardProjection.strandColor (I.graph G) (I.points G p).1 = StandardProjection.strandColor G p.1 := by
  obtain ⟨b|a,t⟩ := p <;> rfl

def cut {z : ℝ} {A : Set ℝ} (L : CutContext G z A) : CutContext (I.graph G) (I.heightMap z) A where
  points := L.points.map (I.points G)
  complete p := by
    obtain ⟨p,rfl⟩ := (I.points G).surjective p
    rw [List.mem_map_of_injective (I.points G).injective,L.complete,I.location]
    simp only [I.strictMono.injective.eq_iff]
  ordered := by
    rw [List.pairwise_map]
    exact L.ordered.imp fun {p q} hp ↦ by simpa only [I.location] using hp
  regular p hp := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    rw [I.tangent]
    exact mul_ne_zero (I.speed _).ne' (L.regular x hx)

theorem cut_colors {z : ℝ} {A : Set ℝ} (L : CutContext G z A) : (I.cut G L).colors = L.colors := by
  simp only [CutContext.colors_eq_map,cut,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,I.sign,I.color]

def feature : LocalFeature G → LocalFeature (I.graph G)
  | .crossing p q h hp hq => .crossing _ _ ((I.overcrossing_iff G p q).mpr h)
      (by rw [I.tangent]; exact mul_ne_zero (I.speed _).ne' hp)
      (by rw [I.tangent]; exact mul_ne_zero (I.speed _).ne' hq)
  | .minimum p h => .minimum _ ((I.event_occurs G (.minimum p)).mpr h)
  | .maximum p h => .maximum _ ((I.event_occurs G (.maximum p)).mpr h)
  | .coupon q => .coupon q

theorem feature_event (F : LocalFeature G) : (I.feature G F).event = I.events G F.event := by cases F <;> rfl

theorem feature_read (F : LocalFeature G) : (I.feature G F).read = F.read := by
  cases F with
  | coupon q => rfl
  | minimum p h | maximum p h =>
    have dir : (I.graph G).surface.direction (I.points G p).1 = G.surface.direction p.1 := by
      obtain ⟨b|a,t⟩ := p <;> rfl
    simp only [feature,LocalFeature.read,I.tangent,dir]
    erw [I.color G p]
  | crossing p q h hp hq =>
    have reg (r : G.surface.CorePoint) (u v) : regularColor (I.graph G) (I.points G r) u = regularColor G r v := by
      simp only [regularColor,I.sign,I.color]
    dsimp only [feature,LocalFeature.read]
    erw [reg p _ hp,reg q _ hq]
    have slope (r : G.surface.CorePoint) : ((I.graph G).surface.tangent (I.points G r)).1 /
        ((I.graph G).surface.tangent (I.points G r)).2 =
        ((G.surface.tangent r).1/(G.surface.tangent r).2) / deriv I.heightMap (G.surface.location r).2 := by
      rw [I.tangent]
      dsimp only
      rw [div_div,mul_comm]
    simp only [slope,congrArg Prod.snd h.1,div_lt_div_iff_of_pos_right (I.speed _)]

variable (D : StandardProjection G)

/-- Compatibility with the center level at which a coupon reads its neighboring strands. -/
def PreservesCouponCenters : Prop := ∀ q, I.heightMap (((D.frame q).bottom + (D.frame q).top) / 2) =
    (I.heightMap (D.frame q).bottom + I.heightMap (D.frame q).top) / 2

theorem event_center (hc : I.PreservesCouponCenters G D) (e : Event G) :
    I.heightMap ((e.lower D + e.upper D)/2) =
      ((I.events G e).lower (I.projection G D) + (I.events G e).upper (I.projection G D))/2 := by
  rw [I.event_lower,I.event_upper]
  cases e <;> first | exact hc _ | simp only [Event.lower,Event.upper,add_self_div_two]

variable (hc : I.PreservesCouponCenters G D)

def castCut {z w : ℝ} {A B : Set ℝ} {J : ColoredRibbonSurface C s t}
    (h : z = w) (k : A = B) (L : CutContext J z A) : CutContext J w B := h ▸ k ▸ L

theorem castCut_colors {z w : ℝ} {A B : Set ℝ} {J : ColoredRibbonSurface C s t}
    (h : z = w) (k : A = B) (L : CutContext J z A) : (castCut h k L).colors = L.colors := by
  subst w B
  rfl

def slice (S : HorizontalSlice D) : HorizontalSlice (I.projection G D) where
  feature := I.feature G S.feature
  leftContext := castCut (by rw [I.feature_event,← I.event_center G D hc]) (by rw [I.feature_event,I.event_left])
    (I.cut G S.leftContext)
  rightContext := castCut (by rw [I.feature_event,← I.event_center G D hc]) (by rw [I.feature_event,I.event_right])
    (I.cut G S.rightContext)

theorem slice_left (S : HorizontalSlice D) : (I.slice G D hc S).leftContext.colors = S.leftContext.colors :=
  (castCut_colors _ _ (I.cut G S.leftContext)).trans (I.cut_colors G _)

theorem slice_right (S : HorizontalSlice D) : (I.slice G D hc S).rightContext.colors = S.rightContext.colors :=
  (castCut_colors _ _ (I.cut G S.rightContext)).trans (I.cut_colors G _)

include hc

theorem exists_slices {a b : List (SignedColor C)} (d : Slices D a b) :
    ∃ n : Slices (I.projection G D) a b, n.events = d.events.map (I.events G) ∧ n.readWord = d.readWord := by
  induction d with
  | vertical a => exact ⟨.vertical a,rfl,rfl⟩
  | step S rest ih =>
    obtain ⟨n,he,hw⟩ := ih
    obtain ⟨d,hd,hr⟩ := Slices.exists_step_read (I.slice G D hc S) _ _ S.feature.read.2.2
      (I.slice_left G D hc S) (I.slice_right G D hc S) (I.feature_read G S.feature) n
    refine ⟨d,hd.trans ?_,hr.trans ?_⟩
    · exact congrArg₂ List.cons (I.feature_event G S.feature) he
    · exact congrArg S.word.comp hw

theorem exists_slicing (d : SlicedProjection D) :
    ∃ n : SlicedProjection (I.projection G D), n.slices.events = d.slices.events.map (I.events G) ∧
      n.readWord = d.readWord := by
  obtain ⟨a,he,hw⟩ := I.exists_slices G D hc d.slices
  refine ⟨⟨I.generic G D d.generic,a,?_,?_⟩,he,hw⟩
  · intro e
    obtain ⟨e,rfl⟩ := (I.events G).surjective e
    rw [he,List.mem_map_of_injective (I.events G).injective,d.complete,I.event_occurs]
  · rw [he,List.pairwise_map]
    exact d.ordered.imp fun {e f} h ↦ by
      rw [I.event_upper,I.event_lower]
      exact I.strictMono h

end

end Turaev94.RibbonGraphs.HeightShift.Deformation
