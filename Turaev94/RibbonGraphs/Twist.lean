/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integral twists of a ribbon

Rotate the transverse interval of a vertical band through an integral number of full turns
around its directed axis. The angular profile is constant in both boundary collars. A positive
turn is right-handed about increasing height in the ambient right-handed orientation (Turaev
I.2.1–2.3).
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory
open scoped ContDiff Real

noncomputable section

namespace Twist

def angle (n : ℤ) (z : ℝ) := (n:ℝ) * (2*Real.pi) * crossingTime z

theorem smooth_angle (n : ℤ) : ContDiff ℝ ∞ (angle n) := contDiff_const.mul contDiff_crossingTime

def cosine (n : ℤ) (z : ℝ) := Real.cos (angle n z)
def sine (n : ℤ) (z : ℝ) := Real.sin (angle n z)

theorem square_sum (n : ℤ) (z : ℝ) : cosine n z ^ 2 + sine n z ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem smooth_cosine (n : ℤ) : ContDiff ℝ ∞ (cosine n) := Real.contDiff_cos.comp (smooth_angle n)
theorem smooth_sine (n : ℤ) : ContDiff ℝ ∞ (sine n) := Real.contDiff_sin.comp (smooth_angle n)

theorem boundary_angle (n : ℤ) {z : ℝ} (h : z ≤ 1/4 ∨ 3/4 ≤ z) :
    cosine n z = 1 ∧ sine n z = 0 := by
  rcases h with h|h
  · simp only [cosine,sine,angle,crossingTime_bottom h,mul_zero,Real.cos_zero,Real.sin_zero,and_self]
  · have hs := Real.sin_int_mul_two_pi_sub 0 n
    rw [sub_zero,Real.sin_zero,neg_zero] at hs
    simp only [cosine,sine,angle,crossingTime_top h,mul_one,Real.cos_int_mul_two_pi,hs,and_self]

def radius (p : ℝ × ℝ) : ℝ := -1/10 + (1/5)*p.1

def param (n : ℤ) (p : ℝ × ℝ) : Space :=
  (1 + radius p * cosine n p.2, radius p * sine n p.2, p.2)

def differential (n : ℤ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] Space :=
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  let axis (h : ℝ → ℝ) :=
    radius p • (deriv h p.2 • dz) + h p.2 • ((1/5 : ℝ) • dx)
  (axis (cosine n)).prod ((axis (sine n)).prod dz)

theorem fderiv_param (n : ℤ) (p : ℝ × ℝ) : fderiv ℝ (param n) p = differential n p := by
  let dx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let dz := ContinuousLinearMap.snd ℝ ℝ ℝ
  have dr : HasFDerivAt radius ((1/5 : ℝ) • dx) p :=
    (dx.hasFDerivAt.const_mul (1/5 : ℝ)).const_add _
  have dh (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) := dr.mul <|
    (hh.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p dz.hasFDerivAt
  exact (((dh (cosine n) (smooth_cosine n)).const_add 1).prodMk
    ((dh (sine n) (smooth_sine n)).prodMk dz.hasFDerivAt)).fderiv

theorem smooth_param (n : ℤ) : ContDiff ℝ ∞ (param n) := by
  have hr : ContDiff ℝ ∞ radius := contDiff_const.add (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.add (hr.mul ((smooth_cosine n).comp contDiff_snd))).prodMk
    ((hr.mul ((smooth_sine n).comp contDiff_snd)).prodMk contDiff_snd)

def band (n : ℤ) (dir : Base) : Band where
  param := param n
  smooth := smooth_param n
  immersion p _ := by
    rw [fderiv_param]
    intro a b h
    have ht : a.2 = b.2 := congrArg (fun v : Space ↦ v.2.2) h
    have equality (h : ℝ → ℝ) (hw : radius p*(deriv h p.2*a.2) + h p.2*(1/5*a.1) =
        radius p*(deriv h p.2*b.2) + h p.2*(1/5*b.1)) :
        h p.2 = 0 ∨ a.1 = b.1 := by
      rw [ht] at hw
      rcases (mul_eq_mul_left_iff.mp (add_left_cancel hw)) with he|he
      · exact Or.inr (by linarith)
      · exact Or.inl he
    rcases equality (cosine n) (congrArg Prod.fst h) with hc|h'
    · rcases equality (sine n) (congrArg (fun v : Space ↦ v.2.1) h) with hs|h'
      · have := square_sum n p.2
        rw [hc,hs] at this
        norm_num at this
      · exact Prod.ext h' ht
    · exact Prod.ext h' ht
  embedding := by
    rintro ⟨s,t⟩ _ ⟨u,v⟩ _ h
    have ht : t = v := congrArg (fun x : Space ↦ x.2.2) h
    subst v
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun x : Space ↦ x.2.1) h
    change 1 + radius (s,t) * cosine n t = 1 + radius (u,t) * cosine n t at hx
    change radius (s,t) * sine n t = radius (u,t) * sine n t at hy
    rcases mul_eq_mul_right_iff.mp (add_left_cancel hx) with hr|hc
    · exact Prod.ext (by unfold radius at hr; linarith) rfl
    · rcases mul_eq_mul_right_iff.mp hy with hr|hs
      · exact Prod.ext (by unfold radius at hr; linarith) rfl
      · have := square_sum n t
        rw [hc,hs] at this
        norm_num at this
  start := dir

theorem param_on_collar (n : ℤ) (s t : ℝ) (h : t ≤ 1/4 ∨ 3/4 ≤ t) :
    param n (s,t) = rectangleParam (0 : Fin 1) (s,t) := by
  obtain ⟨hc,hs⟩ := boundary_angle n h
  rw [param, radius, hc, hs, mul_one, mul_zero, rectangleParam_apply]
  apply Prod.ext
  · simp only [Fin.val_zero,Nat.cast_zero]
    ring
  · rfl

theorem base_eq (n : ℤ) (dir e : Base) :
    (band n dir).base e = standardInterval (0 : Fin 1) e.coordinate := by
  rw [← verticalBand_base (0 : Fin 1) dir e]
  apply Set.image_congr
  intro s _
  exact param_on_collar _ _ _ (by cases e <;> norm_num [Base.coordinate])

theorem mem_collar (n : ℤ) (dir : Base) (p : Space) (h : p.2.2 ≤ 1/4 ∨ 3/4 ≤ p.2.2) :
    p ∈ (band n dir).support ↔ p ∈ (verticalBand (0 : Fin 1) dir).support := by
  constructor
  · rintro ⟨⟨s,t⟩,hs,rfl⟩
    exact ⟨(s,t),hs,(param_on_collar n s t h).symm⟩
  · rintro ⟨⟨s,t⟩,hs,rfl⟩
    refine ⟨(s,t),hs,param_on_collar n s t ?_⟩
    change (rectangleParam (0 : Fin 1) (s,t)).2.2 ≤ 1/4 ∨ 3/4 ≤ (rectangleParam (0 : Fin 1) (s,t)).2.2 at h
    rwa [rectangleParam_apply] at h

/-- The smooth function cutting out the helicoidal surface in the slab. -/
def sheet (n : ℤ) (p : Space) : ℝ := (p.1-1)*sine n p.2.2 - p.2.1*cosine n p.2.2

theorem smooth_sheet (n : ℤ) : ContDiff ℝ ∞ (sheet n) :=
  ((contDiff_fst.sub contDiff_const).mul ((smooth_sine n).comp (contDiff_snd.comp contDiff_snd))).sub
    ((contDiff_fst.comp contDiff_snd).mul ((smooth_cosine n).comp (contDiff_snd.comp contDiff_snd)))

theorem sheet_regular (n : ℤ) (p : Space) : fderiv ℝ (sheet n) p ≠ 0 := by
  let dx := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let dz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hg (g : ℝ → ℝ) (h : ContDiff ℝ ∞ g) :=
    (h.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p dz.hasFDerivAt
  have ho : HasFDerivAt (sheet n)
      (((p.1-1) • (deriv (sine n) p.2.2 • dz) + sine n p.2.2 • dx) -
      (p.2.1 • (deriv (cosine n) p.2.2 • dz) + cosine n p.2.2 • transverseCoord)) p :=
    ((dx.hasFDerivAt.sub_const 1).mul (hg (sine n) (smooth_sine n))).sub
      (transverseCoord.hasFDerivAt.mul (hg (cosine n) (smooth_cosine n)))
  rw [ho.fderiv]
  intro h
  have hs := DFunLike.congr_fun h (1,0,0)
  have hc := DFunLike.congr_fun h (0,1,0)
  norm_num [dx,dz,transverseCoord] at hs hc
  have hnorm := square_sum n p.2.2
  rw [hs,hc] at hnorm
  norm_num at hnorm

theorem sheet_zero (n : ℤ) (dir : Base) {p : Space} (hp : p ∈ (band n dir).support) :
    sheet n p = 0 := by
  obtain ⟨⟨s,t⟩,_,rfl⟩ := hp
  change ((1+radius (s,t)*cosine n t)-1)*sine n t-(radius (s,t)*sine n t)*cosine n t = 0
  ring

/-- The preferred transverse direction along the twisted ribbon. -/
def normal (n : ℤ) (p : Space) : Space := (sine n p.2.2,-cosine n p.2.2,0)

theorem positive_normal (n : ℤ) (dir : Base) : (band n dir).positivelyOriented (normal n) := by
  intro p _
  change 0 < orientedVolume (fderiv ℝ (param n) p _) (fderiv ℝ (param n) p _) (normal n (param n p))
  rw [fderiv_param]
  norm_num [orientedVolume,differential,normal,param]
  nlinarith [square_sum n p.2]

abbrev pieces (n : ℤ) (dir : Base) : RibbonPieces where
  bands := 1
  annuli := 0
  coupons := 0
  band _ := band n dir
  annulus := Fin.elim0
  coupon := Fin.elim0

theorem pieces_support (n : ℤ) (dir : Base) : (pieces n dir).support = (band n dir).support := by
  simp only [RibbonPieces.support,pieces,iUnion_const,iUnion_of_empty,union_empty]

/-- The geometric ribbon with the specified integer number of full turns. -/
def surface (n : ℤ) (dir : Base) : RibbonSurface 1 1 where
  toRibbonPieces := pieces n dir
  arity q := q.elim0
  ends := verticalEnds 1
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases e <;> exact base_eq n dir _
  disjoint_bands := fun i j h ↦ (h (Subsingleton.elim (α := Fin 1) i j)).elim
  disjoint_annuli i := i.elim0
  disjoint_coupons i := i.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p hp := by
    rw [pieces_support] at hp
    obtain ⟨a,ha,rfl⟩ := hp
    exact ha.2
  smooth_seams p _ := ⟨univ, sheet n, isOpen_univ, trivial, smooth_sheet n, sheet_regular n p,
    fun x hx ↦ sheet_zero n dir (pieces_support n dir ▸ hx.2)⟩
  orientation := by
    have h : Continuous (normal n) :=
      ((smooth_sine n).continuous.comp (continuous_snd.comp continuous_snd)).prodMk
        (((smooth_cosine n).continuous.comp (continuous_snd.comp continuous_snd)).neg.prodMk continuous_const)
    refine ⟨normal n,h.continuousOn,fun _ ↦ positive_normal n dir,fun a ↦ a.elim0,fun q ↦ q.elim0,?_⟩
    intro p _ hz
    have h' : p.2.2 ≤ 1/4 ∨ 3/4 ≤ p.2.2 := by rcases hz with h|h <;> rw [h] <;> norm_num
    obtain ⟨hc,hs⟩ := boundary_angle n h'
    norm_num [orientedVolume,normal,hs,hc]
  collars := by
    refine ⟨1/4,by norm_num,by norm_num,fun p h ↦ ?_, fun p h ↦ ?_⟩
    · rw [pieces_support,mem_collar n dir p (.inl h.2),mem_verticalBand_iff]
      constructor
      · exact fun hp ↦ ⟨0,hp.1⟩
      · rintro ⟨i,hi⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨hi,h.1,by linarith [h.2]⟩
    · rw [pieces_support,mem_collar n dir p (.inr (by linarith [h.1])),mem_verticalBand_iff]
      constructor
      · exact fun hp ↦ ⟨0,hp.1⟩
      · rintro ⟨i,hi⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨hi,by linarith [h.1],h.2⟩

variable {C : Type*} [Category* C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C]

/-- A colored twist; the two elementary twists are the instances `n = 1` and `n = -1`. -/
def coloredTangle (n : ℤ) (a : SignedColor C) : ColoredRibbonTangle C [a] [a] :=
  ⟨{ surface := surface n (strandStart a)
     bandColor := fun _ ↦ strandColor a
     annulusColor := Fin.elim0
     input_colors := fun i ↦ by
       change Fin 1 at i
       fin_cases i
       cases a <;> rfl
     output_colors := fun i ↦ by
       change Fin 1 at i
       fin_cases i
       cases a <;> rfl
     couponColor := fun q ↦ q.elim0 }, rfl⟩

end Twist

end

end Turaev94.RibbonGraphs
