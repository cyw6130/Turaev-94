/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainSurface

/-!
# Color transport at the surviving ends

A directed band starts at the bottom of its new parameter rectangle. Its
old base at a surviving port is initial exactly when the corresponding
new base is initial. Thus all exterior and coupon slots keep their signs.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackAssembly

open Set CategoryTheory MonoidalCategory LateralPlacement StackPorts
noncomputable section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)

def bandColor (i : Fin (pieces G H).bands) : C := ((bandEquiv G H).symm i).val.color G H

def annulusColor (i : Fin (pieces G H).annuli) : C :=
  Sum.elim (Sum.elim G.annulusColor H.annulusColor) (fun A ↦ A.val.color G H) ((annulusEquiv G H).symm i)

private def withSign {ar : Fin c → Base → ℕ} (p : Port k l c ar) (away : Bool) (V : C) : SignedColor C :=
  let positive := match p with
    | .input _ | .coupon _ .top _ => !away
    | .output _ | .coupon _ .bottom _ => away
  if positive then .down V else .up V

private theorem signed_at_port (p : Target G.surface H.surface) :
    let z := oldEnd G.surface H.surface p
    (surface G H).signedColor (bandColor G H) p =
      withSign p (decide (z.1.start G H = z.2)) (stackBandData G H z.1).2.2 := by
  dsimp only
  let A := ((componentEnds G H).symm p).1
  let a := ((componentEnds G H).symm p).2
  let b := (JoinedBand.endPiece G H A a).val
  have hc : A.val.color G H = (stackBandData G H b).2.2 :=
    (congrArg (JoinedBand.color G H) (JoinedBand.endPiece G H A a).property).symm
  have he : ((surface G H).ends.symm p) = (bandEquiv G H A,a) := ends_symm_apply G H p
  have hbase : (Base.bottom = a) ↔ (b.start G H = b.originalBase G H a) := by
    generalize a = d
    cases d
    · simp [StackBand.originalBase]
    · simp [StackBand.originalBase,Base.eq_opposite_iff_ne]
  unfold RibbonSurface.signedColor
  rw [he,← source_of_port G H p]
  have hstart : ((surface G H).band ((bandEquiv G H) A)).start = .bottom := by
    change ((pieces G H).band _).start = _
    rw [band_apply,(bandOf_spec ..).start]
  have hV : bandColor G H (bandEquiv G H A) = (stackBandData G H b).2.2 := by
    simpa only [bandColor,Equiv.symm_apply_apply] using hc
  dsimp only
  rw [hstart,hV,decide_eq_decide.mpr hbase]
  cases p with
  | input _ | output _ => rfl
  | coupon _ d _ => cases d <;> rfl

theorem signed_input (i : Fin r.length) : (surface G H).signedColor (bandColor G H) (.input i) = r[i] := by
  exact (signed_at_port G H (.input i)).trans (G.input_colors i)

theorem signed_output (i : Fin t.length) : (surface G H).signedColor (bandColor G H) (.output i) = t[i] := by
  exact (signed_at_port G H (.output i)).trans (H.output_colors i)

theorem signed_lower_coupon (q : Fin G.surface.coupons) (d : Base) (i : Fin (G.surface.arity q d)) :
    (surface G H).signedColor (bandColor G H) (lowerCoupon G.surface H.surface q d i) =
      G.surface.signedColor G.bandColor (.coupon q d i) := by
  rw [signed_at_port]; simp only [oldEnd,original_lowerCoupon]
  cases d <;> rfl

theorem signed_upper_coupon (q : Fin H.surface.coupons) (d : Base) (i : Fin (H.surface.arity q d)) :
    (surface G H).signedColor (bandColor G H) (upperCoupon G.surface H.surface q d i) =
      H.surface.signedColor H.bandColor (.coupon q d i) := by
  rw [signed_at_port]; simp only [oldEnd,original_upperCoupon]
  cases d <;> rfl

theorem lower_boundary (q : Fin G.surface.coupons) (d : Base) :
    (surface G H).couponBoundary (bandColor G H) (q.castAdd H.surface.coupons) d =
      G.surface.couponBoundary G.bandColor q d := by
  apply List.ext_getElem
  · simp [RibbonSurface.couponBoundary,surface,combinedArity]
  · intro n _ h
    have hn : n < G.surface.arity q d := by simpa [RibbonSurface.couponBoundary] using h
    simp only [RibbonSurface.couponBoundary,List.getElem_ofFn]
    exact signed_lower_coupon G H q d ⟨n,hn⟩

theorem upper_boundary (q : Fin H.surface.coupons) (d : Base) :
    (surface G H).couponBoundary (bandColor G H) (Fin.natAdd G.surface.coupons q) d =
      H.surface.couponBoundary H.bandColor q d := by
  apply List.ext_getElem
  · simp [RibbonSurface.couponBoundary,surface,combinedArity]
  · intro n _ h
    have hn : n < H.surface.arity q d := by simpa [RibbonSurface.couponBoundary] using h
    simp only [RibbonSurface.couponBoundary,List.getElem_ofFn]
    exact signed_upper_coupon G H q d ⟨n,hn⟩

abbrev couponHom (q : Fin (pieces G H).coupons) :=
  boundaryObject ((surface G H).couponBoundary (bandColor G H) q .bottom) ⟶
    boundaryObject ((surface G H).couponBoundary (bandColor G H) q .top)

theorem lower_couponHom (q : Fin G.surface.coupons) : couponHom G H (q.castAdd H.surface.coupons) =
    (boundaryObject (G.surface.couponBoundary G.bandColor q .bottom) ⟶
      boundaryObject (G.surface.couponBoundary G.bandColor q .top)) := by
  unfold couponHom
  rw [lower_boundary,lower_boundary]

theorem upper_couponHom (q : Fin H.surface.coupons) : couponHom G H (Fin.natAdd G.surface.coupons q) =
    (boundaryObject (H.surface.couponBoundary H.bandColor q .bottom) ⟶
      boundaryObject (H.surface.couponBoundary H.bandColor q .top)) := by
  unfold couponHom
  rw [upper_boundary,upper_boundary]

/-- Decorate the stack with the descended component colors and original coupon morphisms. -/
def coloredSurface : ColoredRibbonSurface C r t where
  surface := surface G H
  bandColor := bandColor G H
  annulusColor := annulusColor G H
  input_colors := signed_input G H
  output_colors := signed_output G H
  couponColor := Fin.addCases (motive := couponHom G H)
    (fun q ↦ cast (lower_couponHom G H q).symm (G.couponColor q))
    (fun q ↦ cast (upper_couponHom G H q).symm (H.couponColor q))

end

end Turaev94.RibbonGraphs.StackAssembly
