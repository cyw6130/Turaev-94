/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.DepthTranslation

/-!
# Events and regular cuts under translation in depth

The parameter bijection carries event occurrence in both directions. When
both lifts are in standard position their coupon frames agree in the picture
plane, so the event levels and the two ordered cut contexts also agree.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.DepthTranslation

open CategoryTheory Set StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (b : DepthTranslation) (G : ColoredRibbonSurface C s t)

/-- Relabel candidate events with the same original core parameters and coupon numbers. -/
def eventEquiv : Event G ≃ Event (b.lift G) where
  toFun
    | .crossing p q => .crossing (b.pointEquiv G p) (b.pointEquiv G q)
    | .minimum p => .minimum (b.pointEquiv G p)
    | .maximum p => .maximum (b.pointEquiv G p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((b.pointEquiv G).symm p) ((b.pointEquiv G).symm q)
    | .minimum p => .minimum ((b.pointEquiv G).symm p)
    | .maximum p => .maximum ((b.pointEquiv G).symm p)
    | .coupon q => .coupon q
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

theorem interiorParameter (p : G.surface.CorePoint) :
    (b.lift G).surface.InteriorParameter (b.pointEquiv G p) ↔ G.surface.InteriorParameter p := by
  obtain ⟨_ | _,z⟩ := p <;> rfl

theorem event_occurs (e : Event G) : (b.eventEquiv G e).Occurs ↔ e.Occurs := by
  cases e with
  | crossing p q => exact b.overcrossing G p q
  | coupon => rfl
  | minimum p | maximum p =>
    apply and_congr (b.interiorParameter G p)
    dsimp only [pointEquiv,Equiv.coe_fn_mk]
    rw [b.heightFunction G p.1]

variable (D : StandardProjection G) (E : StandardProjection (b.lift G))

theorem event_lower (e : Event G) : (b.eventEquiv G e).lower E = e.lower D := by
  cases e with
  | coupon q => exact (b.frame_coordinates G D E q).2.2.1
  | crossing p _ | minimum p | maximum p => exact congrArg Prod.snd (b.location G p)

theorem event_upper (e : Event G) : (b.eventEquiv G e).upper E = e.upper D := by
  cases e with
  | coupon q => exact (b.frame_coordinates G D E q).2.2.2
  | crossing p _ | minimum p | maximum p => exact congrArg Prod.snd (b.location G p)

theorem event_left (e : Event G) : (b.eventEquiv G e).left E = e.left D := by
  cases e with
  | coupon q => exact (b.frame_coordinates G D E q).1
  | crossing p _ | minimum p | maximum p => exact congrArg Prod.fst (b.location G p)

theorem event_right (e : Event G) : (b.eventEquiv G e).right E = e.right D := by
  cases e with
  | coupon q => exact (b.frame_coordinates G D E q).2.1
  | crossing p _ | minimum p | maximum p => exact congrArg Prod.fst (b.location G p)

/-- The transported feature contains the actual regularity and occurrence proofs on the new lift. -/
def mapFeature : LocalFeature G → LocalFeature (b.lift G)
  | .crossing p q h hp hq => .crossing _ _ ((b.overcrossing G p q).mpr h)
      (by rw [b.tangent G p]; exact hp) (by rw [b.tangent G q]; exact hq)
  | .minimum p h => .minimum _ ((b.event_occurs G (.minimum p)).mpr h)
  | .maximum p h => .maximum _ ((b.event_occurs G (.maximum p)).mpr h)
  | .coupon q => .coupon q

theorem mapFeature_event (f : LocalFeature G) :
    (b.mapFeature G f).event = b.eventEquiv G f.event := by cases f <;> rfl

theorem mapFeature_read (f : LocalFeature G) : (b.mapFeature G f).read = f.read := by
  cases f with
  | crossing p q h hp hq =>
    simp only [mapFeature,LocalFeature.read]
    erw [b.regularColor_eq G p _ hp,b.regularColor_eq G q _ hq]
    simp only [b.tangent G p,b.tangent G q]
  | minimum p h | maximum p h =>
    simp only [mapFeature,LocalFeature.read]
    erw [b.tangent G p]
    obtain ⟨_ | _,z⟩ := p <;> rfl
  | coupon => rfl

/-- Keep the left-to-right order of every ordinary strand at a cut. -/
def mapContext {z : ℝ} {R : Set ℝ} (L : CutContext G z R) : CutContext (b.lift G) z R where
  points := L.points.map (b.pointEquiv G)
  complete p := by
    obtain ⟨q,rfl⟩ := (b.pointEquiv G).surjective p
    rw [b.location G q, List.mem_map_of_injective (b.pointEquiv G).injective]
    exact L.complete q
  ordered := L.ordered.map _ (fun p q h ↦ by rw [b.location G p,b.location G q]; exact h)
  regular p h := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [b.tangent G q]
    exact L.regular q hq

theorem mapContext_colors {z : ℝ} {R : Set ℝ} (L : CutContext G z R) :
    (b.mapContext G L).colors = L.colors := by
  simp only [CutContext.colors,mapContext,List.attach_map,List.map_map]
  apply List.map_congr_left
  intro p _
  exact b.regularColor_eq G p.val (by rw [b.tangent]; exact L.regular _ p.property) (L.regular _ p.property)

end

end Turaev94.RibbonGraphs.DepthTranslation
