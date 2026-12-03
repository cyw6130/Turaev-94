/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Vertical
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The geometric crossing

Move two vertically directed bands past one another with distinct depths in the slab. The
width direction stays horizontal and the curves are constant in projection near both boundary
planes. The viewer sees the preferred side, along the negative second coordinate. Reversing
the depth interchanges the overcrossing and undercrossing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

/-- A horizontally translated vertical ribbon. The translation varies smoothly with height. -/
def shiftedParam {n : ℕ} (i : Fin n) (f g : ℝ → ℝ) (p : ℝ × ℝ) : Space :=
  rectangleParam i p + (f p.2, g p.2, 0)

theorem shiftedParam_apply {n : ℕ} (i : Fin n) (f g : ℝ → ℝ) (s t : ℝ) :
    shiftedParam i f g (s,t) = ((i.val : ℝ) + 1 - 1/10 + s/5 + f t,g t,t) := by
  rw [shiftedParam, rectangleParam_apply]
  simp only [Prod.mk_add_mk, zero_add, add_zero]

/-- The derivative contributed by the displacement of the center curve. -/
def shiftLinear (u v : ℝ) : (ℝ × ℝ) →L[ℝ] Space :=
  (u • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((v • ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

theorem shiftedParam_fderiv {n : ℕ} (i : Fin n) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    fderiv ℝ (shiftedParam i f g) p = verticalLinear + shiftLinear (deriv f p.2) (deriv g p.2) := by
  have hf' := (hf.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hg' := (hg.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  exact ((verticalLinear.hasFDerivAt.const_add _).add
    (hf'.prodMk (hg'.prodMk (hasFDerivAt_const 0 p)))).fderiv

/-- An embedded band obtained by displacing a vertical band without twisting its width. -/
def shiftedBand {n : ℕ} (i : Fin n) (dir : Base) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Band where
  param := shiftedParam i f g
  smooth := by
    apply (contDiff_const.add verticalLinear.contDiff).add
    exact (hf.comp contDiff_snd).prodMk ((hg.comp contDiff_snd).prodMk contDiff_const)
  immersion p _ := by
    rw [shiftedParam_fderiv i hf hg]
    intro a b h
    have ht := congrArg (fun z : Space ↦ z.2.2) h
    change a.2 + 0 = b.2 + 0 at ht
    rw [add_zero,add_zero] at ht
    have hs := congrArg Prod.fst h
    change (1 / 5 : ℝ) * a.1 + deriv f p.2 * a.2 = 1 / 5 * b.1 + deriv f p.2 * b.2 at hs
    rw [ht] at hs
    exact Prod.ext (by linarith) ht
  embedding := by
    rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ h
    simp only [shiftedParam_apply, Prod.mk.injEq] at h
    obtain ⟨h,_,rfl⟩ := h
    exact Prod.ext (by linarith) rfl
  start := dir

theorem mem_shiftedBand_iff {n : ℕ} (i : Fin n) (dir : Base) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Space) :
    p ∈ (shiftedBand i dir f g hf hg).support ↔
      (p.1 - f p.2.2,p.2.1 - g p.2.2,p.2.2) ∈ standardInterval i p.2.2 ∧ p.2.2 ∈ Icc 0 1 := by
  rcases p with ⟨x,y,z⟩
  rw [← mem_verticalBand_iff i dir (x-f z,y-g z,z)]
  constructor
  · rintro ⟨⟨s,t⟩,hs,h⟩
    change shiftedParam i f g (s,t) = (x,y,z) at h
    simp only [shiftedParam_apply, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨(s,t), hs, ?_⟩
    change rectangleParam i (s,t) = _
    rw [rectangleParam_apply, add_sub_cancel_right, sub_self]
  · rintro ⟨⟨s,t⟩,hs,h⟩
    change rectangleParam i (s,t) = (x - f z,y-g z,z) at h
    simp only [rectangleParam_apply, Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,rfl⟩ := h
    refine ⟨(s,t), hs, ?_⟩
    change shiftedParam i f g (s,t) = _
    rw [shiftedParam_apply]
    congr 2 <;> linarith

/-- Smooth height parameter for a crossing, constant outside the middle half of the slab. -/
def crossingTime (z : ℝ) := Real.smoothTransition (2*z-1/2)

theorem contDiff_crossingTime : ContDiff ℝ ∞ crossingTime :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem crossingTime_bottom {z : ℝ} (h : z ≤ 1/4) : crossingTime z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem crossingTime_top {z : ℝ} (h : 3/4 ≤ z) : crossingTime z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Displacement in the first coordinate of the two crossing bands. -/
def crossingHorizontal (i : Fin 2) (z : ℝ) : ℝ :=
  if i = 0 then crossingTime z else -crossingTime z

/-- Positive `depth` pushes the initially right-hand band away from the viewer. -/
def crossingDepth (depth : ℝ) (i : Fin 2) (z : ℝ) : ℝ :=
  if i = 0 then 0 else depth * crossingTime z * (1 - crossingTime z)

theorem contDiff_crossingHorizontal (i : Fin 2) : ContDiff ℝ ∞ (crossingHorizontal i) := by
  unfold crossingHorizontal
  by_cases h : i = 0
  · simpa only [ite_eq_left h] using contDiff_crossingTime
  · simpa only [ite_eq_right h] using contDiff_crossingTime.neg

theorem contDiff_crossingDepth (d : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (crossingDepth d i) := by
  unfold crossingDepth
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    exact contDiff_const
  · simp only [ite_eq_right h]
    exact (contDiff_const.mul contDiff_crossingTime).mul (contDiff_const.sub contDiff_crossingTime)

/-- The two actual embedded strips of a crossing, with individually chosen core directions. -/
def crossingBand (d : ℝ) (dir : Fin 2 → Base) (i : Fin 2) : Band :=
  shiftedBand i (dir i) (crossingHorizontal i) (crossingDepth d i)
    (contDiff_crossingHorizontal i) (contDiff_crossingDepth d i)

theorem crossingBand_disjoint {d : ℝ} (hd : d ≠ 0) (dir : Fin 2 → Base) :
    Disjoint (crossingBand d dir 0).support (crossingBand d dir 1).support := by
  rw [Set.disjoint_left]
  intro p a b
  have h₀ := (mem_shiftedBand_iff _ _ _ _ p).1 a
  have h₁ := (mem_shiftedBand_iff _ _ _ _ p).1 b
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [standardInterval, mem_ofPred_eq, mem_Icc, crossingDepth, crossingHorizontal,
    ite_true, ite_eq_right h10, sub_zero, Fin.val_zero, Nat.cast_zero, Fin.val_one,
    Nat.cast_one, zero_add, sub_neg_eq_add] at h₀ h₁
  have hx : d * crossingTime p.2.2 * (1 - crossingTime p.2.2) = 0 := by
    linarith [h₀.1.2.1, h₁.1.2.1]
  rcases mul_eq_zero.mp hx with h|h
  · have t := (mul_eq_zero.mp h).resolve_left hd
    linarith [h₀.1.1.2, h₁.1.1.1]
  · linarith [h₀.1.1.1, h₁.1.1.2]

/-- The horizontal sections of a shifted band, including its two bases. -/
theorem shiftedBand_slice {n : ℕ} (i : Fin n) (dir : Base) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Space) (j : Fin n)
    (h₁ : (j.val : ℝ) = i.val + f p.2.2) (h₂ : g p.2.2 = 0) :
    p ∈ (shiftedBand i dir f g hf hg).support ↔
      p ∈ standardInterval j p.2.2 ∧ p.2.2 ∈ Icc 0 1 := by
  rw [mem_shiftedBand_iff, h₂, sub_zero]
  simp only [standardInterval, mem_ofPred_eq, mem_Icc, h₁, and_true]
  constructor <;> rintro ⟨⟨⟨h,h'⟩,hy⟩,hz⟩ <;> exact ⟨⟨⟨by linarith, by linarith⟩,hy⟩,hz⟩

theorem crossingBand_bottom (d : ℝ) (dir : Fin 2 → Base) (i : Fin 2)
    (p : Space) (hz : p.2.2 ∈ Icc 0 (1/4)) :
    p ∈ (crossingBand d dir i).support ↔ p ∈ standardInterval i p.2.2 := by
  unfold crossingBand
  rw [shiftedBand_slice i (dir i) _ _ p i ?_ ?_]
  · exact and_iff_left ⟨hz.1, by linarith [hz.2]⟩
  · simp only [crossingHorizontal, crossingTime_bottom hz.2, neg_zero, ite_self, add_zero]
  · simp only [crossingDepth, crossingTime_bottom hz.2, mul_zero, zero_mul, ite_self]

theorem crossingBand_top (d : ℝ) (dir : Fin 2 → Base) (i : Fin 2)
    (p : Space) (hz : p.2.2 ∈ Icc (3/4) 1) :
    p ∈ (crossingBand d dir i).support ↔ p ∈ standardInterval i.rev p.2.2 := by
  unfold crossingBand
  rw [shiftedBand_slice i (dir i) _ _ p i.rev ?_ ?_]
  · exact and_iff_left ⟨by linarith [hz.1],hz.2⟩
  · fin_cases i <;> norm_num [Fin.rev, crossingHorizontal, crossingTime_top hz.1]
  · simp only [crossingDepth, crossingTime_top hz.1, sub_self, mul_zero, ite_self]

theorem shiftedBand_base {n : ℕ} (i : Fin n) (dir : Base) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (e : Base) :
    (shiftedBand i dir f g hf hg).base e =
      (shiftedBand i dir f g hf hg).support ∩ {p | p.2.2 = e.coordinate} := by
  ext p
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨(shiftedBand i dir f g hf hg).base_subset_support e ⟨s,hs,rfl⟩, ?_⟩
    change (shiftedParam i f g (s,e.coordinate)).2.2 = e.coordinate
    rw [shiftedParam_apply]
  · rintro ⟨⟨⟨s,t⟩,hst,rfl⟩, he⟩
    change (shiftedParam i f g (s,t)).2.2 = e.coordinate at he
    rw [shiftedParam_apply] at he
    exact ⟨s,hst.1,by rw [← he]⟩

/-- Slots of the crossing, in which the two top slots have exchanged places. -/
def crossingEnds : Fin 2 × Base ≃ Port 2 2 0 (fun q ↦ q.elim0) where
  toFun
    | (i,.bottom) => .input i
    | (i,.top) => .output i.rev
  invFun
    | .input i => (i,.bottom)
    | .output j => (j.rev,.top)
    | .coupon q _ _ => q.elim0
  left_inv := by rintro ⟨i,_|_⟩ <;> first | rfl | exact congrArg (fun j ↦ (j,Base.top)) i.rev_rev
  right_inv := by rintro (i|j|q) <;> first | rfl | exact congrArg Port.output j.rev_rev | exact q.elim0

def crossingPieces (d : ℝ) (dir : Fin 2 → Base) : RibbonPieces where
  bands := 2
  annuli := 0
  coupons := 0
  band := crossingBand d dir
  annulus := Fin.elim0
  coupon := Fin.elim0

theorem mem_crossingPieces (d : ℝ) (dir : Fin 2 → Base) (p : Space) :
    p ∈ (crossingPieces d dir).support ↔ ∃ i, p ∈ (crossingBand d dir i).support := by
  simp only [RibbonPieces.support, crossingPieces, mem_union, mem_iUnion, IsEmpty.exists_iff,
    or_false]

/-- The defining function of a horizontally shifted sheet, whose derivative in the depth
direction equals one. -/
def heightSheet (g : ℝ → ℝ) (p : Space) : ℝ := p.2.1 - g p.2.2

theorem heightSheet_regular (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (p : Space) :
    fderiv ℝ (heightSheet g) p ≠ 0 := by
  let h : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd := (hg.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p h.hasFDerivAt
  have ht : HasFDerivAt (heightSheet g) (transverseCoord - deriv g p.2.2 • h) p :=
    transverseCoord.hasFDerivAt.sub hd
  rw [ht.fderiv]
  intro hn
  have h' := DFunLike.congr_fun hn (0,1,0)
  norm_num [transverseCoord,h] at h'

/-- A genuine three-dimensional smooth collared crossing with arbitrary directions of the two
bands. Positive depth places the initially left-hand band over the initially right-hand band. -/
def crossingSurface (d : ℝ) (hd : d ≠ 0) (dir : Fin 2 → Base) : RibbonSurface 2 2 where
  toRibbonPieces := crossingPieces d dir
  arity q := q.elim0
  ends := crossingEnds
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by
    change Fin 2 at i
    cases e
    · change (crossingBand d dir i).base .bottom = standardInterval i 0
      unfold crossingBand
      rw [shiftedBand_base]
      ext ⟨x,y,z⟩
      constructor
      · rintro ⟨hs,(rfl : z = 0)⟩
        exact (crossingBand_bottom d dir i (x,y,0) (by norm_num)).1 hs
      · intro h
        obtain rfl := h.2.2
        exact ⟨(crossingBand_bottom d dir i (x,y,0) (by norm_num)).2 h, rfl⟩
    · change (crossingBand d dir i).base .top = standardInterval i.rev 1
      unfold crossingBand
      rw [shiftedBand_base]
      ext ⟨x,y,z⟩
      constructor
      · rintro ⟨hs,(rfl : z = 1)⟩
        exact (crossingBand_top d dir i (x,y,1) (by norm_num)).1 hs
      · intro h
        obtain rfl := h.2.2
        exact ⟨(crossingBand_top d dir i (x,y,1) (by norm_num)).2 h, rfl⟩
  disjoint_bands := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact crossingBand_disjoint hd dir | exact (crossingBand_disjoint hd dir).symm
  disjoint_annuli i := i.elim0
  disjoint_coupons i := i.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p h := by
    obtain ⟨i,hi⟩ := (mem_crossingPieces _ _ _).1 h
    exact ((mem_shiftedBand_iff _ _ _ _ p).1 hi).2
  smooth_seams p h := by
    obtain ⟨i,hi⟩ := (mem_crossingPieces _ _ _).1 h
    have hij : Disjoint (crossingBand d dir i).support (crossingBand d dir i.rev).support := by
      fin_cases i <;> first | exact crossingBand_disjoint hd dir | exact (crossingBand_disjoint hd dir).symm
    refine ⟨(crossingBand d dir i.rev).supportᶜ, heightSheet (crossingDepth d i),
      (crossingBand d dir i.rev).isCompact_support.isClosed.isOpen_compl,
      Set.disjoint_left.mp hij hi, ?_, heightSheet_regular _ (contDiff_crossingDepth d i) _, ?_⟩
    · exact transverseCoord.contDiff.sub ((contDiff_crossingDepth d i).comp
        (contDiff_snd.comp contDiff_snd))
    · rintro x ⟨hx,hx'⟩
      obtain ⟨j,hj⟩ := (mem_crossingPieces _ _ _).1 hx'
      have : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
      obtain rfl | rfl := this
      · exact ((mem_shiftedBand_iff _ _ _ _ x).1 hj).1.2.1
      · exact (hx hj).elim
  orientation := by
    refine ⟨fun _ ↦ (0,-1,0), continuousOn_const, ?_, fun a ↦ a.elim0, fun q ↦ q.elim0,
      fun _ _ _ ↦ ?_⟩
    · intro i p _
      change 0 < orientedVolume (fderiv ℝ (shiftedParam i _ _) p _) (fderiv ℝ (shiftedParam i _ _) p _) _
      rw [shiftedParam_fderiv i (contDiff_crossingHorizontal i) (contDiff_crossingDepth d i)]
      norm_num [orientedVolume, verticalLinear, shiftLinear]
    · norm_num [orientedVolume]
  collars := by
    refine ⟨1/4, by norm_num, by norm_num, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [mem_crossingPieces]
      exact exists_congr fun i ↦ crossingBand_bottom _ _ _ _ hp
    · have hz : p.2.2 ∈ Icc (3/4) 1 := ⟨by linarith [hp.1],hp.2⟩
      rw [mem_crossingPieces]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨i.rev,(crossingBand_top _ _ _ _ hz).1 hi⟩
      · rintro ⟨j,hj⟩
        exact ⟨j.rev,(crossingBand_top _ _ _ _ hz).2 (by rwa [Fin.rev_rev])⟩


end

end Turaev94.RibbonGraphs
