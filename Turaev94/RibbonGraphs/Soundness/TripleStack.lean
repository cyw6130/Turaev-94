/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.TripleStrips
public import Turaev94.RibbonGraphs.Soundness.CutStack
public import Turaev94.RibbonGraphs.Soundness.BraidHeight

/-!
# Geometric stacks for the two resolved triple points

Retiming carries the binary stacking levels back to the two regular cuts.
The same ordered labels follow each complete band through both gluings.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open Set Filter CategoryTheory HeightStrip
open scoped Topology ContDiff

noncomputable section

/-- A smooth clock taking the two binary stacking levels to the regular cut heights. -/
def stackTime (z : ℝ) :=
  z/4 + (11/32)*Real.smoothTransition (2*z) + (13/32)*Real.smoothTransition (4*z-3)

theorem smooth_stackTime : ContDiff ℝ ∞ stackTime := by
  unfold stackTime
  fun_prop

theorem stackTime_at_faces :
    stackTime (1/2) = faceHeight 1 ∧ stackTime (3/4) = faceHeight 2 := by
  norm_num [stackTime,faceHeight,Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.zero_of_nonpos]

/-- The two positive transition terms add to the constant speed of one quarter. -/
def clock : BraidHeight where
  toFun := stackTime
  smooth := smooth_stackTime
  positive z := by
    let g := fun x : ℝ ↦ (11/32)*Real.smoothTransition (2*x) + (13/32)*Real.smoothTransition (4*x-3)
    have hg : Monotone g := by
      intro a b hab
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith : 2*a ≤ 2*b)) (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith : 4*a-3 ≤ 4*b-3)) (by norm_num))
    have gs : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have d := ((hasDerivAt_id z).div_const 4).add ((gs.differentiable (by decide) z).hasDerivAt)
    have eq : stackTime = (fun x : ℝ ↦ x/4) + g := by funext x; unfold stackTime g; dsimp; ring
    simp only [id_eq] at d
    rw [eq,d.deriv]
    exact add_pos_of_pos_of_nonneg (by norm_num) hg.deriv_nonneg
  zero := by norm_num [stackTime,Real.smoothTransition.zero_of_nonpos]
  one := by norm_num [stackTime,Real.smoothTransition.one_of_one_le]
  onto y := by
    let l := min 0 (4*y)
    let u := max 1 (4*y)
    have hl : l ≤ 0 := min_le_left ..
    have hu : 1 ≤ u := le_max_left ..
    have low : stackTime l ≤ y := by
      rw [stackTime,Real.smoothTransition.zero_of_nonpos (by linarith : 2*l ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : 4*l-3 ≤ 0)]
      linarith [show l ≤ 4*y from min_le_right ..]
    have high : y ≤ stackTime u := by
      rw [stackTime,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*u),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4*u-3)]
      linarith [show 4*y ≤ u from le_max_right ..]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (hl.trans (zero_le_one.trans hu))
      smooth_stackTime.continuous.continuousOn ⟨low,high⟩
    exact ⟨x,hx⟩

private def colorsAt {C : Type*} (r : Bool) (a b c : SignedColor C) : Fin 4 → List (SignedColor C)
  | 0 => [a,b,c]
  | 1 => faceColors r 1 a b c
  | 2 => faceColors r 2 a b c
  | 3 => [c,b,a]

private def slotAt {C : Type*} (r : Bool) (j : Fin 4) (a b c : SignedColor C) :
    Fin 3 ≃ Fin (colorsAt r a b c j).length :=
  (faceSlot r j).trans (finCongr (by fin_cases j <;> simp [colorsAt,faceColors]))

private theorem color_at {C : Type*} (r : Bool) (j : Fin 4) (a b c : SignedColor C) (i : Fin 3) :
    ![a,b,c] i = (colorsAt r a b c j).get (slotAt r j a b c i) := by
  cases r <;> fin_cases j <;> fin_cases i <;> rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The whole resolved triple point in the time coordinate used for binary stacking. -/
def timed (r : Bool) (a b c : SignedColor C) : ColoredRibbonSurface C [a,b,c] [c,b,a] :=
  { (tangle (bias r) a b c).val with
    surface := ((strips (bias r)).reparam clock).surface (fun i ↦ strandStart (![a,b,c] i)) }

theorem ambientIsotopic_timed (r : Bool) (a b c : SignedColor C) :
    AmbientIsotopic (timed r a b c) (tangle (bias r) a b c).val := by
  let A := timed r a b c
  let B := (tangle (bias r) a b c).val
  obtain ⟨I,he⟩ := clock.exists_isotopy
  have chart (i : Fin 3) (p : ℝ × ℝ) : I.endpoint ((A.surface.band i).param p) =
      (clock.patch (B.surface.band i).toSmoothPatch).param p := by
    rcases p with ⟨u,z⟩
    rw [he]
    change (_,_,_) = shiftedParam i _ _ (u,clock.toFun z)
    rw [shiftedParam_apply]
    change (((shiftedParam i _ _ (u,z)).1),((shiftedParam i _ _ (u,z)).2.1),_) = _
    have hz : ((A.surface.band i).param (u,z)).2.2 = z := by
      change (shiftedParam i _ _ (u,z)).2.2 = z
      rw [shiftedParam_apply]
    simp only [shiftedParam_apply,hz]
    rfl
  refine ⟨I,⟨{
    bands := Equiv.refl _, annuli := Equiv.refl _, coupons := Equiv.refl _
    band_color := fun _ ↦ rfl
    band_surface := fun i ↦ (I.image_orientedSupport (fun p hp ↦
      A.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))) (fun p _ ↦ chart i p)).trans
        (clock.patch_orientedSupport _)
    band_bases := ?_
    annulus_color := fun q ↦ q.elim0, annulus_surface := fun q ↦ q.elim0, annulus_direction := fun q ↦ q.elim0
    coupon_surface := fun q ↦ q.elim0, coupon_bases := fun q ↦ q.elim0, coupon_attachments := fun q ↦ q.elim0
    coupon_boundary := fun q ↦ q.elim0, coupon_color := fun q ↦ q.elim0 }⟩⟩
  intro i
  refine ⟨Equiv.refl _,rfl,fun e ↦ ?_⟩
  refine (SmoothPatch.image_base_of_endpoint (Q := clock.patch (B.surface.band i).toSmoothPatch)
    (fun p _ ↦ chart i p) e).trans ?_
  change (fun u ↦ (B.surface.band i).param (u,clock.toFun e.coordinate)) '' _ = _
  cases e <;> first | rw [show clock.toFun Base.bottom.coordinate = Base.bottom.coordinate from clock.zero] |
    rw [show clock.toFun Base.top.coordinate = Base.top.coordinate from clock.one]
  all_goals rfl

/-- The two intermediate faces of a right-associated stack of three tangles. -/
def stackFace : Fin 4 → ℝ := ![0,1/2,3/4,1]

private theorem clock_face (j : Fin 4) : clock.toFun (stackFace j) = faceHeight j := by
  fin_cases j
  · exact clock.zero
  · exact stackTime_at_faces.1
  · exact stackTime_at_faces.2
  · exact clock.one

/-- Each binary stack interval contains exactly its designated original crossing level. -/
theorem cutHeight_mem_stack_interval (r : Bool) (j k : Fin 3) :
    cutHeight r j ∈ Ioo (clock.toFun (stackFace k.castSucc)) (clock.toFun (stackFace k.succ)) ↔
      j = (if r then k else k.rev) := by
  rw [clock_face,clock_face]
  exact cutHeight_mem_eventStrip r j k

private theorem exists_product_timed (r : Bool) (a b c : SignedColor C) :
    ∃ (J : AmbientIsotopy) (hc : J.Collared), (∀ τ p, (J.forward (τ,p)).2.2 = p.2.2) ∧
      (∀ τ p k, clock.toFun p.2.2 = cutHeight r k → J.forward (τ,p) = p) ∧
      ∀ j, HasBandCollar (J.mapColoredSurface (timed r a b c) hc).surface
        (stackFace j) (faceSlot r j) := by
  obtain ⟨I,hI,ht,fixed,collar⟩ := exists_collared_resolution r a b c
  let J := clock.reparamIsotopy I ht
  refine ⟨J,clock.reparamIsotopy_collared I ht hI,fun _ _ ↦ rfl,?_,?_⟩
  · intro τ p k he
    let q : Space := (p.1,p.2.1,clock.toFun p.2.2)
    change ((I.forward (τ,q)).1,(I.forward (τ,q)).2.1,p.2.2) = p
    rw [fixed τ q k he]
  intro j
  have tend := clock.smooth.continuous.continuousWithinAt.tendsto_nhdsWithin
    (x := stackFace j) (s := Icc (0:ℝ) 1) (t := Icc (0:ℝ) 1) (fun _ hz ↦ clock.maps_unit hz)
  rw [clock_face] at tend
  filter_upwards [tend.eventually (collar j)] with z prod
  intro i u hu
  let X := shiftedParam i (horizontal (bias r) i ∘ clock.toFun) (depth i ∘ clock.toFun) (u,z)
  let Y := shiftedParam i (horizontal (bias r) i) (depth i) (u,clock.toFun z)
  have e : (X.1,X.2.1,clock.toFun X.2.2) = Y := by simp [X,Y,shiftedParam_apply]
  have atY : I.endpoint Y = rectangleParam (faceSlot r j i) (u,clock.toFun z) := prod i u hu
  change ((I.endpoint (X.1,X.2.1,clock.toFun X.2.2)).1,
    (I.endpoint (X.1,X.2.1,clock.toFun X.2.2)).2.1,X.2.2) = _
  rw [e,atY,rectangleParam_apply,rectangleParam_apply]
  change (_,_,(shiftedParam i _ _ (u,z)).2.2) = _
  rw [shiftedParam_apply]
  rfl

/-- Each resolved triple point is ambient isotopic to a right-associated geometric stack.
The three tangle charts are the full rescaled restrictions of one representative.
Their boundary lists give the signed colors in the two intermediate orders. -/
theorem exists_stacked_resolution (r : Bool) (a b c : SignedColor C) :
    ∃ (K : ColoredRibbonSurface C [a,b,c] [c,b,a])
      (L : ColoredRibbonSurface C [a,b,c] (faceColors r 1 a b c))
      (M : ColoredRibbonSurface C (faceColors r 1 a b c) (faceColors r 2 a b c))
      (H : ColoredRibbonSurface C (faceColors r 2 a b c) [c,b,a])
      (U : ColoredRibbonSurface C (faceColors r 1 a b c) [c,b,a]),
      (∃ (J : AmbientIsotopy) (hc : J.Collared), K = J.mapColoredSurface (timed r a b c) hc ∧
        (∀ τ p, (J.forward (τ,p)).2.2 = p.2.2) ∧
        ∀ τ p k, clock.toFun p.2.2 = cutHeight r k → J.forward (τ,p) = p) ∧
      AmbientIsotopic (tangle (bias r) a b c).val K ∧ Nonempty (StackedRepresentative L U K) ∧
      Nonempty (StackedRepresentative M H U) ∧
      ∃ (j : Fin 3 ≃ Fin K.surface.bands) (l : Fin 3 ≃ Fin L.surface.bands)
        (m : Fin 3 ≃ Fin M.surface.bands) (h : Fin 3 ≃ Fin H.surface.bands),
        ∀ i p, p ∈ unitSquare →
          compressHeight 0 ((L.surface.band (l i)).param p) =
            (K.surface.band (j i)).param (p.1,(half .bottom).height p.2) ∧
          compressHeight (1/2) (compressHeight 0 ((M.surface.band (m i)).param p)) =
            (K.surface.band (j i)).param (p.1,(half .top).height ((half .bottom).height p.2)) ∧
          compressHeight (1/2) (compressHeight (1/2) ((H.surface.band (h i)).param p)) =
            (K.surface.band (j i)).param (p.1,(half .top).height ((half .top).height p.2)) := by
  obtain ⟨J,hJ,ht,fixed,collar⟩ := exists_product_timed r a b c
  let K := J.mapColoredSurface (timed r a b c) hJ
  have height (i : Fin K.surface.bands) (p : ℝ × ℝ) (_ : p ∈ unitSquare) :
      ((K.surface.band i).param p).2.2 = p.2 := by
    refine (ht 1 (((timed r a b c).surface.band i).param p)).trans ?_
    rcases p with ⟨u,z⟩
    change (shiftedParam i _ _ (u,z)).2.2 = z
    rw [shiftedParam_apply]
  let cut (j : Fin 4) : ColoredCut K (stackFace j) (colorsAt r a b c j) :=
    { slot := slotAt r j a b c
      collar := collar j
      color i := by
        refine Eq.trans ?_ (color_at r j a b c i)
        change (if strandStart (![a,b,c] i) = .top then SignedColor.down (strandColor (![a,b,c] i))
          else SignedColor.up (strandColor (![a,b,c] i))) = ![a,b,c] i
        cases (![a,b,c] i) <;> rfl }
  let L := (betweenCuts K height (half .bottom) (cut 0) (cut 1)).val
  let U := (betweenCuts K height (half .top) (cut 1) (cut 3)).val
  have uh := betweenCuts_height K height (half .top) (cut 1) (cut 3)
  have subcut {w z} (f : ColoredCut K ((half .top).height z) w) : ColoredCut U z w :=
    ColoredCut.restrict K height (half .top) (cut 1) (cut 3) z f
  let lo : ColoredCut U 0 (faceColors r 1 a b c) :=
    subcut (by simpa [half,HeightStrip.height,stackFace,colorsAt] using cut 1)
  let mid : ColoredCut U (1/2) (faceColors r 2 a b c) :=
    subcut (by convert cut 2 using 1 <;> norm_num [half,HeightStrip.height,stackFace,colorsAt])
  let hi : ColoredCut U 1 [c,b,a] :=
    subcut (by simpa [half,HeightStrip.height,stackFace,colorsAt] using cut 3)
  let M := (betweenCuts U uh (half .bottom) lo mid).val
  let H := (betweenCuts U uh (half .top) mid hi).val
  refine ⟨K,L,M,H,U,⟨J,hJ,rfl,ht,fixed⟩,?_,⟨stackedHalves K height (cut 0) (cut 1) (cut 3) rfl rfl⟩,
    ⟨stackedHalves U uh lo mid hi rfl rfl⟩,Equiv.refl _,Equiv.refl _,Equiv.refl _,Equiv.refl _,?_⟩
  · apply (ColoredRibbonSurface.isotopyClass_eq_iff ..).mp
    exact (ambientIsotopic_timed r a b c).isotopyClass_eq.symm.trans
      (J.ambientIsotopic_mapColoredSurface _ hJ).isotopyClass_eq
  · intro i p _
    refine ⟨compress_half_band .bottom _ _,?_,?_⟩
    · exact (congrArg (compressHeight (1/2)) (compress_half_band .bottom (U.surface.band i) p)).trans
        (compress_half_band .top (K.surface.band i) _)
    · exact (congrArg (compressHeight (1/2)) (compress_half_band .top (U.surface.band i) p)).trans
        (compress_half_band .top (K.surface.band i) _)

end

end Turaev94.RibbonGraphs.TriplePoint
