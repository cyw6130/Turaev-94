/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.OrientedPresentation

/-!
# Changing the directions and colors of annuli in a fixed drawing

Reversal changes the directed core but preserves the sheet orientation, chart,
crossing data, and coupon attachments. In particular the same projection is
generic and its event heights and blackboard self-writhes are preserved.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

namespace RibbonSurface

/-- Reverse the specified core directions on the same oriented ribbon surface. -/
def reverseAnnuli {k l : ℕ} (G : RibbonSurface k l) (reverse : Fin G.annuli → Bool) :
    RibbonSurface k l :=
  { G with annulus := fun a ↦ { G.annulus a with increasing := (G.annulus a).increasing ^^ reverse a } }

end RibbonSurface

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

/-- Replace the colors and directions of the annular components of a colored graph. -/
def ColoredRibbonSurface.changeAnnuli (G : ColoredRibbonSurface C s t)
    (rev : Fin G.surface.annuli → Bool) (color : Fin G.surface.annuli → C) :
    ColoredRibbonSurface C s t :=
  { G with surface := G.surface.reverseAnnuli rev, annulusColor := color }

namespace StandardProjection

variable {G : ColoredRibbonSurface C s t} (D : StandardProjection G)
    (rev : Fin G.surface.annuli → Bool) (color : Fin G.surface.annuli → C)

/-- The angular and band parameters are unchanged at each point of the core. -/
def changeAnnuliPoint : G.surface.CorePoint ≃ (G.changeAnnuli rev color).surface.CorePoint where
  toFun
    | ⟨.inl b, t⟩ => ⟨.inl b, t⟩
    | ⟨.inr a, t⟩ => ⟨.inr a, t⟩
  invFun
    | ⟨.inl b, t⟩ => ⟨.inl b, t⟩
    | ⟨.inr a, t⟩ => ⟨.inr a, t⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

theorem location_changeAnnuliPoint (p : G.surface.CorePoint) : (G.changeAnnuli rev color).surface.location (changeAnnuliPoint rev color p) = G.surface.location p := by
  rcases p with ⟨_ | _,_⟩ <;> rfl

theorem tangent_changeAnnuliPoint (p : G.surface.CorePoint) : (G.changeAnnuli rev color).surface.tangent (changeAnnuliPoint rev color p) = G.surface.tangent p := by
  rcases p with ⟨_ | _,_⟩ <;> rfl

theorem depth_changeAnnuliPoint (p : G.surface.CorePoint) : (G.changeAnnuli rev color).surface.depthCoord (changeAnnuliPoint rev color p) = G.surface.depthCoord p := by
  rcases p with ⟨_ | _,_⟩ <;> rfl

theorem interior_changeAnnuliPoint (p : G.surface.CorePoint) :
    (G.changeAnnuli rev color).surface.InteriorParameter (changeAnnuliPoint rev color p) ↔ G.surface.InteriorParameter p := by
  rcases p with ⟨_ | _,_⟩ <;> rfl

theorem attached_changeAnnuliPoint (p : G.surface.CorePoint) (q) :
    (G.changeAnnuli rev color).surface.AttachedAt (changeAnnuliPoint rev color p) q ↔ G.surface.AttachedAt p q := by
  rcases p with ⟨_ | _,_⟩ <;> rfl

theorem overcrossing_changeAnnuliPoint (p q : G.surface.CorePoint) :
    (G.changeAnnuli rev color).surface.Overcrossing (changeAnnuliPoint rev color p) (changeAnnuliPoint rev color q) ↔ G.surface.Overcrossing p q := by
  simp only [RibbonSurface.Overcrossing, location_changeAnnuliPoint, depth_changeAnnuliPoint]

/-- The same blackboard drawing with the new annulus labels and core directions. -/
def changeAnnuli : StandardProjection (G.changeAnnuli rev color) where
  frame := D.frame
  flat := D.flat
  disjoint_frames := D.disjoint_frames
  band_blackboard := D.band_blackboard
  annulus_blackboard := D.annulus_blackboard
  coupon_blackboard := D.coupon_blackboard
  regular p := by
    obtain ⟨p,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective p
    exact (tangent_changeAnnuliPoint rev color p) ▸ D.regular p
  separated_depth p q := by
    obtain ⟨p,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective p
    obtain ⟨q,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective q
    simpa only [location_changeAnnuliPoint, depth_changeAnnuliPoint, (changeAnnuliPoint (G := G) rev color).injective.ne_iff] using D.separated_depth p q
  double_points p q r := by
    obtain ⟨p,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective p
    obtain ⟨q,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective q
    obtain ⟨r,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective r
    simpa only [overcrossing_changeAnnuliPoint, location_changeAnnuliPoint, (changeAnnuliPoint (G := G) rev color).injective.eq_iff] using D.double_points p q r
  transverse p q := by
    obtain ⟨p,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective p
    obtain ⟨q,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective q
    simpa only [overcrossing_changeAnnuliPoint, tangent_changeAnnuliPoint] using D.transverse p q
  interior_crossings p q := by
    obtain ⟨p,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective p
    obtain ⟨q,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective q
    simpa only [overcrossing_changeAnnuliPoint, interior_changeAnnuliPoint] using D.interior_crossings p q
  coupon_contacts p q := by
    obtain ⟨p,rfl⟩ := (changeAnnuliPoint (G := G) rev color).surjective p
    simpa only [location_changeAnnuliPoint, attached_changeAnnuliPoint] using D.coupon_contacts p q

/-- Identify the events of the two drawings before reading their signs and colors. -/
def Event.changeAnnuli : Event G ≃ Event (G.changeAnnuli rev color) where
  toFun
    | .crossing p q => .crossing (changeAnnuliPoint rev color p) (changeAnnuliPoint rev color q)
    | .minimum p => .minimum (changeAnnuliPoint rev color p)
    | .maximum p => .maximum (changeAnnuliPoint rev color p)
    | .coupon q => .coupon q
  invFun
    | .crossing p q => .crossing ((changeAnnuliPoint rev color).symm p) ((changeAnnuliPoint rev color).symm q)
    | .minimum p => .minimum ((changeAnnuliPoint rev color).symm p)
    | .maximum p => .maximum ((changeAnnuliPoint rev color).symm p)
    | .coupon q => .coupon q
  left_inv e := by cases e <;> simp
  right_inv e := by cases e <;> simp

theorem Event.occurs_changeAnnuli (e : Event G) :
    (Event.changeAnnuli rev color e).Occurs ↔ e.Occurs := by
  rcases e with ⟨⟨_ | _,_⟩,⟨_ | _,_⟩⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨_⟩ <;> rfl

theorem Event.lower_changeAnnuli (e : Event G) :
    (Event.changeAnnuli rev color e).lower (D.changeAnnuli rev color) = e.lower D := by
  rcases e with ⟨⟨_ | _,_⟩,_⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨_⟩ <;> rfl

theorem Event.upper_changeAnnuli (e : Event G) :
    (Event.changeAnnuli rev color e).upper (D.changeAnnuli rev color) = e.upper D := by
  rcases e with ⟨⟨_ | _,_⟩,_⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨⟨_ | _,_⟩⟩ | ⟨_⟩ <;> rfl

/-- Genericity only involves the locations and derivatives of the parametrized charts. -/
theorem IsGeneric.changeAnnuli (hg : D.IsGeneric) : (D.changeAnnuli rev color).IsGeneric where
  finite := by
    convert hg.finite.image (Event.changeAnnuli rev color) using 1
    ext f
    obtain ⟨e,rfl⟩ := (Event.changeAnnuli rev color).surjective f
    rw [(Event.changeAnnuli rev color).injective.mem_set_image]
    exact e.occurs_changeAnnuli rev color
  isolated := by
    rintro e f he hf hne
    obtain ⟨e,rfl⟩ := (Event.changeAnnuli rev color).surjective e
    obtain ⟨f,rfl⟩ := (Event.changeAnnuli rev color).surjective f
    simp only [Event.lower_changeAnnuli, Event.upper_changeAnnuli]
    exact hg.isolated e f ((e.occurs_changeAnnuli rev color).mp he)
      ((f.occurs_changeAnnuli rev color).mp hf) (fun h ↦ hne (congrArg _ h))
  critical_extremum := by rintro ⟨b | a,t⟩ <;> first | exact hg.critical_extremum ⟨.inl b,t⟩ | exact hg.critical_extremum ⟨.inr a,t⟩
  min_nondegenerate := by rintro ⟨b | a,t⟩ <;> first | exact hg.min_nondegenerate ⟨.inl b,t⟩ | exact hg.min_nondegenerate ⟨.inr a,t⟩
  max_nondegenerate := by rintro ⟨b | a,t⟩ <;> first | exact hg.max_nondegenerate ⟨.inl b,t⟩ | exact hg.max_nondegenerate ⟨.inr a,t⟩

end StandardProjection
end Turaev94.RibbonGraphs

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}

/-- The actual signed self-crossing contributions ignore the orientation choice. -/
theorem annulusWrithe_changeAnnuli (rev : Fin G.surface.annuli → Bool)
    (color : Fin G.surface.annuli → C) (d : D.SlicedProjection)
    (d' : (D.changeAnnuli rev color).SlicedProjection) (a : Fin G.surface.annuli) :
    annulusWrithe d' a = annulusWrithe d a := by
  classical
  let E := Event.changeAnnuli (G := G) rev color
  have nodup {H : ColoredRibbonSurface C [] []} {B : StandardProjection H} (s : B.SlicedProjection) :
      s.slices.events.Nodup := by
    apply s.ordered.imp
    intro e f h he
    subst f
    cases e <;> first | exact h.false | exact (not_lt_of_ge (B.frame _).height_pos.le) h
  have perm : d'.slices.events.Perm (d.slices.events.map E) := by
    apply List.perm_ext_iff_of_nodup (nodup d') ((nodup d).map E.injective) |>.mpr
    intro f
    obtain ⟨e,rfl⟩ := E.surjective f
    rw [d'.complete, List.mem_map_of_injective E.injective, d.complete]
    exact e.occurs_changeAnnuli rev color
  have same (e : Event G) : annulusWritheContribution (G.changeAnnuli rev color) a (E e) = annulusWritheContribution G a e := by
    rcases e with ⟨⟨_ | _,_⟩,⟨_ | _,_⟩⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl
  unfold annulusWrithe
  rw [(perm.map _).sum_eq, List.map_map, show annulusWritheContribution (G.changeAnnuli rev color) a ∘ E =
    annulusWritheContribution G a from funext same]

end Turaev94.KirbyCalculus
