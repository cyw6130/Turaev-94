/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Juxtaposition of embedded colored ribbon graphs

In Turaev I.2.2 the tensor product places the first graph to the left of the
second one. Near the lower plane the latter shifts by the number of lower ends
of the first graph. Near the upper plane it shifts by its number of upper ends.
Smooth horizontal translations at intermediate levels put the two compact graphs
on opposite sides of a separating sheet. Each placement transports all the
directed pieces, ordered coupon slots, and colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

/-- A shear of Euclidean space parallel to the horizontal picture axis. -/
def lateralShift (a : ℝ → ℝ) (p : Space) : Space := (p.1 + a p.2.2, p.2)

theorem contDiff_lateralShift {a : ℝ → ℝ} (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (lateralShift a) :=
  (contDiff_fst.add (h.comp (contDiff_snd.comp contDiff_snd))).prodMk contDiff_snd

/-- Translating by the negative profile is the smooth inverse shear. -/
theorem lateralShift_leftInverse (a : ℝ → ℝ) :
    Function.LeftInverse (lateralShift (-a)) (lateralShift a) := by
  rintro ⟨x,y,z⟩
  simp [lateralShift]

/-- Smooth interpolation between the two boundary translations. -/
def boundaryOffset (k l : ℕ) (z : ℝ) : ℝ :=
  k * (1 - Real.smoothTransition (2*z-1/2)) + l * Real.smoothTransition (2*z-1/2)

theorem contDiff_boundaryOffset (k l : ℕ) : ContDiff ℝ ∞ (boundaryOffset k l) := by
  unfold boundaryOffset
  fun_prop

theorem boundaryOffset_lower (k l : ℕ) {z : ℝ} (hz : z ≤ 1/4) : boundaryOffset k l z = k := by
  unfold boundaryOffset
  rw [Real.smoothTransition.zero_of_nonpos (show 2*z-1/2 ≤ 0 by linarith)]
  ring

theorem boundaryOffset_upper (k l : ℕ) {z : ℝ} (hz : 3/4 ≤ z) : boundaryOffset k l z = l := by
  unfold boundaryOffset
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 2*z-1/2 by linarith)]
  ring

theorem boundaryOffset_nonneg (k l : ℕ) (z : ℝ) : 0 ≤ boundaryOffset k l z :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _))

/-- Two smooth shears into regions separated by the sheet
`x = boundaryOffset k l z + 1/2`. The boundary shears are constant on collars. -/
structure LateralPlacement (G : RibbonSurface k l) (H : RibbonSurface k' l') where
  leftShift : ℝ → ℝ
  rightShift : ℝ → ℝ
  left_smooth : ContDiff ℝ ∞ leftShift
  right_smooth : ContDiff ℝ ∞ rightShift
  collars : ∃ δ : ℝ, 0 < δ ∧
    (∀ z ∈ Icc 0 δ, leftShift z = 0 ∧ rightShift z = k) ∧
    ∀ z ∈ Icc (1-δ) 1, leftShift z = 0 ∧ rightShift z = l
  left_side : ∀ p ∈ G.support, (lateralShift leftShift p).1 < boundaryOffset k l p.2.2 + 1/2
  right_side : ∀ p ∈ H.support, boundaryOffset k l p.2.2 + 1/2 < (lateralShift rightShift p).1

namespace LateralPlacement

variable {G : RibbonSurface k l} {H : RibbonSurface k' l'}

/-- Actual side-by-side spatial support. -/
def support (P : LateralPlacement G H) : Set Space :=
  lateralShift P.leftShift '' G.support ∪ lateralShift P.rightShift '' H.support

theorem disjoint (P : LateralPlacement G H) :
    Disjoint (lateralShift P.leftShift '' G.support) (lateralShift P.rightShift '' H.support) := by
  rw [disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hz := congrArg (fun x : Space ↦ x.2.2) he
  change q.2.2 = p.2.2 at hz
  have hr := P.right_side q hq
  rw [he,hz] at hr
  exact (P.left_side p hp).not_gt hr

theorem isCompact_support (P : LateralPlacement G H) : IsCompact P.support :=
  (G.isCompact.image (contDiff_lateralShift P.left_smooth).continuous).union
    (H.isCompact.image (contDiff_lateralShift P.right_smooth).continuous)

/-- Each standard boundary interval is strictly between the two outer dividers. -/
theorem standardInterval_bounds {n : ℕ} (i : Fin n) {p : Space} {z : ℝ}
    (h : p ∈ standardInterval i z) : 1/2 < p.1 ∧ p.1 < n+1/2 := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  constructor
  · linarith [h.1.1,Nat.cast_nonneg (α := ℝ) i.val]
  · linarith [h.1.2]

/-- A profile supported away from the boundary planes, equal to one at the middle levels. -/
def profile (d z : ℝ) : ℝ :=
  Real.smoothTransition ((2*z-d)/d) * Real.smoothTransition ((2*(1-z)-d)/d)

theorem profile_nonneg (d z : ℝ) : 0 ≤ profile d z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem profile_middle {d z : ℝ} (hd : 0 < d) (h₀ : d ≤ z) (h₁ : z ≤ 1-d) : profile d z = 1 := by
  simp [profile, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).2 (by linarith : 1*d ≤ 2*z-d)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).2 (by linarith : 1*d ≤ 2*(1-z)-d))]

theorem profile_lower {d z : ℝ} (hd : 0 < d) (hz : z ≤ d/2) : profile d z = 0 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*z-d ≤ 0) hd.le)]

theorem profile_upper {d z : ℝ} (hd : 0 < d) (hz : 1-d/2 ≤ z) : profile d z = 0 := by
  simp [profile, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : 2*(1-z)-d ≤ 0) hd.le)]

/-- Every pair admits a smooth side-by-side placement. Compactness bounds the displacement
needed away from the ends. In the transition zones all the free bands are vertical. -/
theorem nonempty (G : RibbonSurface k l) (H : RibbonSurface k' l') : Nonempty (LateralPlacement G H) := by
  obtain ⟨a,ha,ha',ga,gb⟩ := G.collars
  obtain ⟨b,hb,_,ha₀,ha₁⟩ := H.collars
  let d := min a b / 2
  have hd : 0 < d := div_pos (lt_min ha hb) (by norm_num)
  have hda : d ≤ a := by dsimp [d]; linarith [min_le_left a b]
  have hdb : d ≤ b := by dsimp [d]; linarith [min_le_right a b]
  have hd' : d < 1/4 := by dsimp [d]; linarith [min_le_left a b]
  obtain ⟨A,hA⟩ := G.isCompact.bddAbove_image (f := (Prod.fst : Space → ℝ)) continuous_fst.continuousOn
  obtain ⟨B,hB⟩ := H.isCompact.bddBelow_image (f := (Prod.fst : Space → ℝ)) continuous_fst.continuousOn
  let M := max A (-B) + 1
  let N := max M 1
  have hN : 0 ≤ N := le_trans zero_le_one (le_max_right M 1)
  have hAN : A + 1 ≤ N := le_trans (add_le_add_left (le_max_left _ _) 1) (le_max_left M 1)
  have hBN : -B + 1 ≤ N := le_trans (add_le_add_left (le_max_right _ _) 1) (le_max_left M 1)
  have hprof : ContDiff ℝ ∞ (profile d) := by unfold profile; fun_prop
  have hpos (z : ℝ) : 0 ≤ N * profile d z := mul_nonneg hN (profile_nonneg d z)
  refine ⟨{ leftShift := fun z ↦ -(N * profile d z)
            rightShift := fun z ↦ boundaryOffset k l z + N * profile d z
            left_smooth := (contDiff_const.mul hprof).neg
            right_smooth := (contDiff_boundaryOffset k l).add (contDiff_const.mul hprof)
            collars := ?_, left_side := ?_, right_side := ?_ }⟩
  · refine ⟨d/2, by linarith, ?_, ?_⟩
    · intro z hz
      simp [profile_lower hd hz.2, boundaryOffset_lower k l (z := z) (by linarith [hz.2])]
    · intro z hz
      simp [profile_upper hd hz.1, boundaryOffset_upper k l (z := z) (by linarith [hz.1])]
  · intro p hp
    change p.1 + -(N * profile d p.2.2) < boundaryOffset k l p.2.2 + 1/2
    by_cases h₀ : p.2.2 ≤ d
    · obtain ⟨i,hi⟩ := (ga p ⟨(G.in_slab p hp).1, h₀.trans hda⟩).1 hp
      rw [boundaryOffset_lower k l (by linarith)]
      linarith [(standardInterval_bounds i hi).2, hpos p.2.2]
    by_cases h₁ : 1-d ≤ p.2.2
    · obtain ⟨i,hi⟩ := (gb p ⟨by linarith, (G.in_slab p hp).2⟩).1 hp
      rw [boundaryOffset_upper k l (by linarith)]
      linarith [(standardInterval_bounds i hi).2, hpos p.2.2]
    · rw [profile_middle hd (by linarith) (by linarith), mul_one]
      have hx : p.1 ≤ A := hA (mem_image_of_mem Prod.fst hp)
      linarith [boundaryOffset_nonneg k l p.2.2]
  · intro p hp
    change boundaryOffset k l p.2.2 + 1/2 < p.1 + (boundaryOffset k l p.2.2 + N * profile d p.2.2)
    by_cases h₀ : p.2.2 ≤ d
    · obtain ⟨i,hi⟩ := (ha₀ p ⟨(H.in_slab p hp).1, h₀.trans hdb⟩).1 hp
      linarith [(standardInterval_bounds i hi).1, hpos p.2.2]
    by_cases h₁ : 1-d ≤ p.2.2
    · obtain ⟨i,hi⟩ := (ha₁ p ⟨by linarith, (H.in_slab p hp).2⟩).1 hp
      linarith [(standardInterval_bounds i hi).1, hpos p.2.2]
    · rw [profile_middle hd (by linarith) (by linarith), mul_one]
      have hx : B ≤ p.1 := hB (mem_image_of_mem Prod.fst hp)
      linarith

theorem mem_shifted_image (a : ℝ → ℝ) (S : Set Space) (x y z : ℝ) :
    (x,y,z) ∈ lateralShift a '' S ↔ (x-a z,y,z) ∈ S := by
  constructor
  · rintro ⟨⟨w,v,t⟩,hw,h⟩
    change (w+a t,v,t) = (x,y,z) at h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    simpa only [add_sub_cancel_right] using hw
  · intro h
    exact ⟨_,h,by simp [lateralShift]⟩

theorem shifted_standardInterval (n : ℕ) (i : Fin m) (x y z : ℝ) :
    (x-n,y,z) ∈ standardInterval i z ↔ (x,y,z) ∈ standardInterval (Fin.natAdd n i) z := by
  change (_ ∈ Icc _ _ ∧ y = 0 ∧ z = z) ↔ _ ∈ Icc _ _ ∧ y = 0 ∧ z = z
  simp only [Fin.val_natAdd, Nat.cast_add, mem_Icc, and_congr_left_iff]
  intro _
  constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith

/-- In each collar the translated union has the full concatenated sequence of standard intervals. -/
theorem standardInterval_append (k k' : ℕ) (x y z : ℝ) :
    (∃ i : Fin k, (x,y,z) ∈ standardInterval i z) ∨
      (∃ j : Fin k', (x-k,y,z) ∈ standardInterval j z) ↔
    ∃ i : Fin (k+k'), (x,y,z) ∈ standardInterval i z := by
  constructor
  · rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · exact ⟨i.castAdd k',hi⟩
    · exact ⟨Fin.natAdd k j,(shifted_standardInterval k j x y z).1 hj⟩
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i,hi⟩
    | right j => exact Or.inr ⟨j,(shifted_standardInterval k j x y z).2 hi⟩

/-- The tensor support has precisely the required vertical collars at its two boundary planes. -/
theorem support_collars (P : LateralPlacement G H) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (∀ x y z : ℝ, z ∈ Icc 0 δ →
        ((x,y,z) ∈ P.support ↔ ∃ i : Fin (k+k'), (x,y,z) ∈ standardInterval i z)) ∧
      ∀ x y z : ℝ, z ∈ Icc (1-δ) 1 →
        ((x,y,z) ∈ P.support ↔ ∃ i : Fin (l+l'), (x,y,z) ∈ standardInterval i z) := by
  obtain ⟨a,ha,ha',g₀,g₁⟩ := G.collars
  obtain ⟨b,hb,_,h₀,h₁⟩ := H.collars
  obtain ⟨c,hc,p₀,p₁⟩ := P.collars
  let d := min a (min b c)
  have hda : d ≤ a := min_le_left _ _
  have hdb : d ≤ b := le_trans (min_le_right _ _) (min_le_left _ _)
  have hdc : d ≤ c := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨d, lt_min ha (lt_min hb hc), hda.trans_lt ha', ?_, ?_⟩
  · intro x y z hz
    obtain ⟨L,R⟩ := p₀ z ⟨hz.1,hz.2.trans hdc⟩
    rw [support, mem_union, mem_shifted_image, mem_shifted_image, L, R, sub_zero,
      g₀ (x,y,z) ⟨hz.1,hz.2.trans hda⟩, h₀ (x-k,y,z) ⟨hz.1,hz.2.trans hdb⟩]
    exact standardInterval_append k k' x y z
  · intro x y z hz
    obtain ⟨L,R⟩ := p₁ z ⟨by linarith [hz.1],hz.2⟩
    rw [support, mem_union, mem_shifted_image, mem_shifted_image, L, R, sub_zero,
      g₁ (x,y,z) ⟨by change 1-a ≤ z; linarith [hz.1],hz.2⟩,
      h₁ (x-l,y,z) ⟨by change 1-b ≤ z; linarith [hz.1],hz.2⟩]
    exact standardInterval_append l l' x y z

/-- Transferring a local defining submersion along a lateral shear, away from a disjoint closed
second surface. The inverse shear pulls a defining function back to the new coordinates. -/
theorem regular_image (G : RibbonSurface k l) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {S : Set Space} (hS : IsClosed S) (sep : Disjoint (lateralShift a '' G.support) S)
    {p : Space} (hp : p ∈ lateralShift a '' G.support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ (lateralShift a '' G.support ∪ S), g x = 0 := by
  obtain ⟨q,hq,rfl⟩ := hp
  let f := lateralShift a
  let j := lateralShift (-a)
  have hf : ContDiff ℝ ∞ f := contDiff_lateralShift ha
  have hj : ContDiff ℝ ∞ j := contDiff_lateralShift ha.neg
  have inv : Function.LeftInverse j f := lateralShift_leftInverse a
  obtain ⟨V,g,hV,hqV,hg,hd,hzero⟩ := G.smooth_seams q hq
  refine ⟨Sᶜ ∩ j ⁻¹' V, g ∘ j, hS.isOpen_compl.inter (hV.preimage hj.continuous),
    ⟨disjoint_left.mp sep (mem_image_of_mem _ hq), by change j (f q) ∈ V; rw [inv]; exact hqV⟩, hg.comp hj, ?_, ?_⟩
  · intro he
    have hfun : (g ∘ j) ∘ f = g := funext fun q ↦ congrArg g (inv q)
    apply hd
    rw [← hfun, fderiv_comp q ((hg.comp hj).differentiable (by simp) _) (hf.differentiable (by simp) _),
      he, ContinuousLinearMap.zero_comp]
  · rintro x ⟨⟨hx,hVx⟩,⟨t,ht,rfl⟩ | hx'⟩
    · change g (j (f t)) = 0
      rw [inv]
      exact hzero t ⟨(inv t) ▸ hVx, ht⟩
    · exact (hx hx').elim

/-- At every point the separated union lies on a regular smooth sheet. -/
theorem locally_regular (P : LateralPlacement G H) (p : Space) (hp : p ∈ P.support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ P.support, g x = 0 := by
  rcases hp with h|h
  · exact regular_image G P.left_smooth
      (H.isCompact.image (contDiff_lateralShift P.right_smooth).continuous).isClosed P.disjoint h
  · simpa only [support, union_comm] using regular_image H P.right_smooth
      (G.isCompact.image (contDiff_lateralShift P.left_smooth).continuous).isClosed P.disjoint.symm h

end LateralPlacement

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v s' t' : List (SignedColor C)}

/-- The parametrized directed pieces of one input appear in the output by the given shear.
Ordered geometric slots and their morphism colors transport with each coupon. -/
structure LateralInclusion (G : ColoredRibbonSurface C s t) (J : ColoredRibbonSurface C s' t')
    (shift : ℝ → ℝ) (bands : Fin G.surface.bands → Fin J.surface.bands)
    (annuli : Fin G.surface.annuli → Fin J.surface.annuli)
    (coupons : Fin G.surface.coupons → Fin J.surface.coupons) : Prop where
  band : ∀ b p, p ∈ unitSquare →
    (J.surface.band (bands b)).param p = lateralShift shift ((G.surface.band b).param p)
  start : ∀ b, (J.surface.band (bands b)).start = (G.surface.band b).start
  band_color : ∀ b, J.bandColor (bands b) = G.bandColor b
  annulus : ∀ a p, p ∈ unitSquare →
    (J.surface.annulus (annuli a)).param p = lateralShift shift ((G.surface.annulus a).param p)
  direction : ∀ a, (J.surface.annulus (annuli a)).increasing = (G.surface.annulus a).increasing
  annulus_color : ∀ a, J.annulusColor (annuli a) = G.annulusColor a
  coupon : ∀ q p, p ∈ unitSquare →
    (J.surface.coupon (coupons q)).param p = lateralShift shift ((G.surface.coupon q).param p)
  attachments : ∀ q e, (G.surface.attachmentImages q e).map (lateralShift shift '' ·) =
    J.surface.attachmentImages (coupons q) e
  boundary : ∀ q e, G.surface.couponBoundary G.bandColor q e =
    J.surface.couponBoundary J.bandColor (coupons q) e
  color : ∀ q, HEq (G.couponColor q) (J.couponColor (coupons q))

/-- All pieces of the juxtaposition come from the two sides exactly once. -/
structure Juxtaposition (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v)
    (J : ColoredRibbonSurface C (s ++ u) (t ++ v)) where
  placement : LateralPlacement G.surface H.surface
  support_eq : J.surface.support = placement.support
  bands : Fin G.surface.bands ⊕ Fin H.surface.bands ≃ Fin J.surface.bands
  annuli : Fin G.surface.annuli ⊕ Fin H.surface.annuli ≃ Fin J.surface.annuli
  coupons : Fin G.surface.coupons ⊕ Fin H.surface.coupons ≃ Fin J.surface.coupons
  left : LateralInclusion G J placement.leftShift (bands ∘ Sum.inl) (annuli ∘ Sum.inl) (coupons ∘ Sum.inl)
  right : LateralInclusion H J placement.rightShift (bands ∘ Sum.inr) (annuli ∘ Sum.inr) (coupons ∘ Sum.inr)

/-- Geometric realization of the tensor product as a separated union of decorated surfaces. -/
def IsJuxtaposition (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v)
    (J : ColoredRibbonSurface C (s ++ u) (t ++ v)) : Prop := Nonempty (Juxtaposition G H J)

end

end Turaev94.RibbonGraphs
