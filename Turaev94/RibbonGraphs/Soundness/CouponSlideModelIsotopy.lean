/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelSurface
public import Turaev94.RibbonGraphs.JuxtaposedSurface

/-!
# The colored ambient coupon slide

The two surfaces have a common numbering, direction and color on every band.
The shear fixes the flat packet pointwise, including the attaching intervals.
It transports the remaining band with its full chart.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set CategoryTheory ElementaryCoupon

variable {C : Type*} (a : SignedColor C) (s t : List (SignedColor C))

/-- Signed colors, indexed by the through band and the two combs. -/
def colorAt : BandIndex s.length t.length → SignedColor C
  | none => a
  | some i => labels s t i

abbrev directedSurface (early : Bool) (sign : CrossingSign) :=
  surface s.length t.length early sign (strandStart ∘ colorAt a s t)

abbrev bandColors : Fin (s.length+t.length+1) → C :=
  strandColor ∘ colorAt a s t ∘ bandIndex s.length t.length

private theorem signed_at (early : Bool) (sign : CrossingSign) (j : BandIndex s.length t.length) (e : Base) :
    (directedSurface a s t early sign).signedColor (bandColors a s t) (ports s.length t.length (j,e)) = colorAt a s t j := by
  let b := (bandIndex s.length t.length).symm j
  have hj : bandIndex s.length t.length b = j := (bandIndex ..).apply_symm_apply j
  have he : (directedSurface a s t early sign).ends.symm (ports s.length t.length (j,e)) = (b,e) := by
    apply (directedSurface a s t early sign).ends.symm_apply_eq.mpr
    change ports _ _ (j,e) = ports _ _ (bandIndex _ _ b,e)
    rw [hj]
  unfold RibbonSurface.signedColor
  rw [he]
  have hd : ((directedSurface a s t early sign).band b).start = strandStart (colorAt a s t j) := by
    change (chart early sign (strandStart ∘ colorAt a s t) (bandIndex _ _ b)).start = _
    rw [hj]
    cases j <;> rfl
  have hc : bandColors a s t b = strandColor (colorAt a s t j) := congrArg (strandColor ∘ colorAt a s t) hj
  dsimp only
  rw [hd,hc]
  rcases j with _ | (i|j) <;> cases e <;> cases h : colorAt a s t _ <;> rfl

abbrev baseSurface (early : Bool) (sign : CrossingSign) :
    RibbonSurface (a::s).length (t++[a]).length :=
  (directedSurface a s t early sign).reindexBoundary rfl (List.length_append (as := t) (bs := [a])).symm

theorem couponBoundary_eq (early : Bool) (sign : CrossingSign) (q : Fin 1) (e : Base) :
    (baseSurface a s t early sign).couponBoundary (bandColors a s t) q e =
      (match e with | .bottom => s | .top => t) := by
  unfold baseSurface
  erw [RibbonSurface.reindex_couponBoundary]
  obtain rfl : q = 0 := Subsingleton.elim _ _
  cases e with
  | bottom =>
    exact (congrArg List.ofFn (funext (fun i ↦ signed_at a s t early sign (some (.inl i)) .top))).trans (@List.ofFn_getElem _ s)
  | top =>
    exact (congrArg List.ofFn (funext (fun i ↦ signed_at a s t early sign (some (.inr i)) .bottom))).trans (@List.ofFn_getElem _ t)

variable [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Both complete decorated endpoints of Figure I.3.1, with the same arbitrary coupon label. -/
def coloredSurface (early : Bool) (sign : CrossingSign) (f : boundaryObject s ⟶ boundaryObject t) :
    ColoredRibbonSurface C (a::s) (t++[a]) where
  surface := baseSurface a s t early sign
  bandColor := bandColors a s t
  annulusColor := Fin.elim0
  input_colors i := by
    change Fin (s.length+1) at i
    unfold baseSurface
    exact (RibbonSurface.reindex_signed_input _ rfl (List.length_append (as := t) (bs := [a])).symm _ i).trans (by
    induction i using Fin.cases with
    | zero => exact signed_at a s t early sign none .bottom
    | succ i => exact signed_at a s t early sign (some (.inl i)) .bottom)
  output_colors i := by
    let he := (List.length_append (as := t) (bs := [a])).symm
    obtain ⟨j,rfl⟩ := (finCongr he).surjective i
    change (baseSurface a s t early sign).signedColor _ (.output (j.cast he)) = _
    unfold baseSurface
    erw [RibbonSurface.reindex_signed_output]
    induction j using Fin.lastCases with
    | last =>
      refine (signed_at a s t early sign none .top).trans ?_
      simp [List.getElem_append_right, colorAt]
    | cast j =>
      refine (signed_at a s t early sign (some (.inr j)) .top).trans ?_
      simp [List.getElem_append_left, j.isLt, colorAt, labels]
  couponColor q := eqToHom (congrArg boundaryObject (couponBoundary_eq a s t early sign q .bottom)) ≫ f ≫
    eqToHom (congrArg boundaryObject (couponBoundary_eq a s t early sign q .top).symm)

variable {s t} (sign : CrossingSign) (f : boundaryObject s ⟶ boundaryObject t)

private theorem band_chart_eq (b : Fin (s.length+t.length+1)) (p : ℝ × ℝ) :
    (isotopy (s.length+1) t.length sign).endpoint
      (((coloredSurface a s t true sign f).surface.band b).param p) =
        ((coloredSurface a s t false sign f).surface.band b).param p := by
  change (isotopy _ _ _).endpoint ((chart true sign _ (bandIndex _ _ b)).param p) =
    (chart false sign _ (bandIndex _ _ b)).param p
  cases bandIndex s.length t.length b with
  | none => exact endpoint_passBand _ _ sign _ p
  | some j =>
    apply forward_plane
    exact congrArg (fun x : Space ↦ x.2.1) ((boxes (combIndex j)).point_apply p.1 p.2)

private theorem coupon_chart_eq (k l : ℕ) (p : ℝ × ℝ) :
    (isotopy k l sign).endpoint ((couponBox k l).point p) =
      (couponBox k l).point p := by
  apply forward_plane
  exact congrArg (fun x : Space ↦ x.2.1) ((couponBox _ _).point_apply p.1 p.2)

/-- The actual decorated slide, including both external boundaries and the coupon label. -/
theorem ambientIsotopic :
    AmbientIsotopic (coloredSurface a s t true sign f) (coloredSurface a s t false sign f) := by
  let G := coloredSurface a s t true sign f
  let H := coloredSurface a s t false sign f
  let I := isotopy (s.length+1) t.length sign
  have band (b : Fin G.surface.bands) : EqOn (I.endpoint ∘ (G.surface.band b).param)
      (H.surface.band b).param unitSquare := fun p _ ↦ band_chart_eq a sign f b p
  have coupon (q : Fin G.surface.coupons) : EqOn (I.endpoint ∘ (G.surface.coupon q).param)
      (H.surface.coupon q).param unitSquare := fun p _ ↦ coupon_chart_eq sign (s.length+1) t.length p
  refine ⟨I, ⟨{
    bands := Equiv.refl _, coupons := Equiv.refl _, annuli := Equiv.refl _
    band_surface := fun i ↦ I.image_orientedSupport
      (fun p hp ↦ G.surface.in_slab p (G.surface.toRibbonPieces.band_subset i hp)) (band i)
    band_bases := fun i ↦ ⟨Equiv.refl _, ?_, SmoothPatch.image_base_of_endpoint (band i)⟩
    band_color := fun _ ↦ rfl
    annulus_surface := fun i ↦ i.elim0, annulus_direction := fun i ↦ i.elim0, annulus_color := fun i ↦ i.elim0
    coupon_surface := fun q ↦ I.image_orientedSupport
      (fun p hp ↦ G.surface.in_slab p (G.surface.toRibbonPieces.coupon_subset q hp)) (coupon q)
    coupon_bases := fun q ↦ SmoothPatch.image_base_of_endpoint (coupon q)
    coupon_attachments := ?_, coupon_boundary := ?_, coupon_color := ?_ }⟩⟩
  · change (chart true sign _ (bandIndex _ _ i)).start = (chart false sign _ (bandIndex _ _ i)).start
    cases bandIndex s.length t.length i <;> rfl
  · intro q e
    simp only [RibbonSurface.attachmentImages, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    dsimp only [Function.comp_apply]
    rw [image_image]
    exact image_congr fun u _ ↦ coupon_chart_eq sign (s.length+1) t.length (u,e.coordinate)
  · exact fun q e ↦ (couponBoundary_eq a s t true sign q e).trans (couponBoundary_eq a s t false sign q e).symm
  · intro q
    have transport {X X' Y Y' : C} (hx : X = boundaryObject s) (hx' : X' = boundaryObject s)
        (hy : boundaryObject t = Y) (hy' : boundaryObject t = Y') :
        HEq (eqToHom hx ≫ f ≫ eqToHom hy) (eqToHom hx' ≫ f ≫ eqToHom hy') := by
      subst X X' Y Y'
      rfl
    exact transport _ _ _ _

end Turaev94.RibbonGraphs.CouponSlide
