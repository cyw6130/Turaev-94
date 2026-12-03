/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
public import Turaev94.RibbonGraphs.RealizationProofs.Planar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Separating the event heights of a juxtaposition

In coordinates relative to the separating sheet of a lateral placement, the left and
right supports have a positive gap. A smooth cutoff across this gap changes height on
the right by a fractional linear map fixing both boundary planes. Its parameter scales
the odds ratio of the height. An entire finite family of interior levels can therefore
be moved above all the levels of the left diagram, including the upper edges of coupons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection
open scoped ContDiff

noncomputable section

namespace HeightShift

/-- A positive smooth denominator agreeing with the identity above one. -/
def positivePart (x : ℝ) := 1 + (x-1) * Real.smoothTransition x

private theorem positivePart_pos (x : ℝ) : 0 < positivePart x := by
  rcases le_or_gt x 0 with h|h
  · simp [positivePart, Real.smoothTransition.zero_of_nonpos h]
  rcases le_or_gt 1 x with g|g
  · simp [positivePart, Real.smoothTransition.one_of_one_le g, h]
  · unfold positivePart
    nlinarith [mul_nonneg (sub_nonneg.mpr g.le)
      (sub_nonneg.mpr (Real.smoothTransition.le_one x))]

def scale (k : ℝ) := Real.exp k / (1 + Real.exp k)

private theorem scale_pos (k : ℝ) : 0 < scale k := by unfold scale; positivity

private theorem scale_le (k : ℝ) : scale k ≤ 1 ∧ scale k ≤ Real.exp k := by
  unfold scale
  constructor <;> apply (div_le_iff₀ (by positivity)).mpr <;> nlinarith [sq_nonneg (Real.exp k)]

/-- Smooth extension of the height change sending the odds ratio to its product with
`exp k`. The extension supplies globally smooth coordinates for an ambient isotopy. -/
def height (k z : ℝ) :=
  let a := scale k
  Real.exp k * z / (a * positivePart ((Real.exp k*z + (1-z))/a))

theorem height_eq {z : ℝ} (hz : z ∈ Icc 0 1) (k : ℝ) :
    height k z = Real.exp k*z / (Real.exp k*z + (1-z)) := by
  have hs := scale_pos k
  obtain ⟨h₁,h₂⟩ := scale_le k
  have ht : 1 ≤ (Real.exp k*z + (1-z)) / scale k := by
    apply (le_div_iff₀ hs).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) hz.1,
      mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hz.2)]
  dsimp only [height, positivePart]
  rw [Real.smoothTransition.one_of_one_le ht]
  field_simp [hs.ne']
  ring_nf

@[fun_prop] theorem contDiff_height : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ height p.1 p.2) := by
  have ha : ContDiff ℝ ∞ scale := by unfold scale; fun_prop (disch := intros; positivity)
  have hb : ContDiff ℝ ∞ positivePart := by unfold positivePart; fun_prop
  dsimp only [height]
  fun_prop (disch := intros; first | exact (scale_pos _).ne' |
    exact mul_ne_zero (scale_pos _).ne' (positivePart_pos _).ne')

private theorem denominator_pos (k : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    0 < Real.exp k*z + (1-z) := by
  rcases eq_or_lt_of_le hz.1 with h|h
  · simp [← h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) h) (sub_nonneg.mpr hz.2)

theorem height_mem (k : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) : height k z ∈ Icc 0 1 := by
  rw [height_eq hz]
  have hd := denominator_pos k hz
  exact ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le hz.1) hd.le,
    (div_le_one hd).mpr (le_add_of_nonneg_right (sub_nonneg.mpr hz.2))⟩

theorem height_add (k l : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    height k (height l z) = height (k+l) z := by
  rw [height_eq (height_mem l hz), height_eq hz l, height_eq hz (k+l), Real.exp_add]
  have hd := (denominator_pos l hz).ne'
  have hp := (denominator_pos k (height_mem l hz)).ne'
  rw [height_eq hz] at hp
  have hq := (denominator_pos (k+l) hz).ne'
  rw [Real.exp_add] at hq
  apply (div_eq_div_iff hp hq).mpr
  field_simp [hd]
  ring

theorem height_zero {z : ℝ} (hz : z ∈ Icc 0 1) : height 0 z = z := by simp [height_eq hz]

theorem height_boundary (k : ℝ) {z : ℝ} (hz : z = 0 ∨ z = 1) : height k z = z := by
  rcases hz with rfl | rfl
  · rw [height_eq (z := 0) (by constructor <;> norm_num)]
    simp
  · rw [height_eq (z := 1) (by constructor <;> norm_num)]
    simp

/-- In coordinates relative to the sheet `x = b(z)`, the selector `a` depends only on
the transverse coordinate. This coordinate is invariant throughout the motion. -/
def motion (a b : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  let x := p.1 - b p.2.2
  let z := height (t * a x) p.2.2
  (x + b z,p.2.1,z)

theorem motion_comp (a b : ℝ → ℝ) (t : ℝ) {p : Space} (hp : p ∈ slab) :
    motion a b (-t) (motion a b t p) = p := by
  obtain ⟨x,y,z⟩ := p
  dsimp [motion]
  simp only [add_sub_cancel_right, height_add _ _ hp, neg_mul, neg_add_cancel, height_zero hp,
    sub_add_cancel]

/-- Retiming relative to a smooth separating sheet, through boundary-fixing slab diffeomorphisms. -/
def isotopy (a b : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : AmbientIsotopy where
  forward p := motion a b p.1 p.2
  backward p := motion a b (-p.1) p.2
  smooth := by unfold motion; fun_prop
  smooth_inv := by unfold motion; fun_prop
  maps_slab _ _ _ hp := height_mem _ hp
  inv_maps_slab _ _ _ hp := height_mem _ hp
  left_inv t _ _ hp := motion_comp a b t hp
  right_inv t _ _ hp := by simpa only [neg_neg] using motion_comp a b (-t) hp
  start p hp := by simp [motion, height_zero hp]
  fixed t _ p hp := by simp [motion, height_boundary _ hp]

theorem strictMonoOn_height (k : ℝ) : StrictMonoOn (height k) (Icc 0 1) := by
  intro z hz w hw h
  rw [height_eq hz, height_eq hw, div_lt_div_iff₀ (denominator_pos k hz) (denominator_pos k hw)]
  nlinarith [mul_pos (Real.exp_pos k) (sub_pos.mpr h)]

/-- A single parameter separates even closed intervals of events on the two sides.
Only the left upper and right lower endpoints enter the bound. -/
theorem exists_separating_height {L R : Set ℝ} (hl : L.Finite) (hr : R.Finite)
    (hL : L ⊆ Ioo 0 1) (hR : R ⊆ Ioo 0 1) :
    ∃ k : ℝ, ∀ u ∈ L, ∀ v ∈ R, u < height k v := by
  let ratio (p : ℝ × ℝ) := p.1*(1-p.2) / ((1-p.1)*p.2)
  obtain ⟨B,hB⟩ := ((hl.prod hr).image ratio).bddAbove
  let M := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right B 0]
  refine ⟨Real.log M, fun u hu v hv ↦ ?_⟩
  obtain ⟨_,hu₁⟩ := hL hu
  obtain ⟨hv₀,hv₁⟩ := hR hv
  have hb := hB (mem_image_of_mem ratio (show (u,v) ∈ L ×ˢ R from ⟨hu,hv⟩))
  have h : u*(1-v) / ((1-u)*v) < M := hb.trans_lt ((le_max_left B 0).trans_lt (lt_add_one _))
  have he := (div_lt_iff₀ (mul_pos (sub_pos.mpr hu₁) hv₀)).mp h
  rw [height_eq ⟨hv₀.le,hv₁.le⟩, lt_div_iff₀ (denominator_pos _ ⟨hv₀.le,hv₁.le⟩), Real.exp_log hM]
  linarith only [he]

end HeightShift

namespace LateralPlacement

/-- An ambient isotopy fixing the left input and applying a uniform change of height
to the right input. Horizontal positions are measured relative to the separating sheet. -/
theorem exists_height_isotopy {G : RibbonSurface k l} {H : RibbonSurface m n}
    (P : LateralPlacement G H) (u : ℝ) :
    ∃ I : AmbientIsotopy,
      (∀ p ∈ G.support, I.endpoint (lateralShift P.leftShift p) = lateralShift P.leftShift p) ∧
      ∀ p ∈ H.support, (I.endpoint (lateralShift P.rightShift p)).2.2 =
        HeightShift.height u p.2.2 := by
  let b (z : ℝ) := boundaryOffset k l z + 1/2
  have hb : ContDiff ℝ ∞ b := (contDiff_boundaryOffset k l).add contDiff_const
  let gap (p : Space) := (lateralShift P.rightShift p).1 - b p.2.2
  have hgap : Continuous gap := ((contDiff_lateralShift P.right_smooth).continuous.fst).sub
    (hb.continuous.comp (continuous_snd.comp continuous_snd))
  obtain ⟨δ,hδ,bound⟩ := H.isCompact.exists_forall_le' hgap.continuousOn
    (fun p hp ↦ sub_pos.mpr (P.right_side p hp))
  let a (x : ℝ) := u * Real.smoothTransition (x/δ)
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.div_const δ))
  refine ⟨HeightShift.isotopy a b ha hb, ?_, ?_⟩
  · intro p hp
    have hx : a ((lateralShift P.leftShift p).1 - b p.2.2) = 0 := by
      dsimp only [a]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (P.left_side p hp).le) hδ.le), mul_zero]
    dsimp only [AmbientIsotopy.endpoint, HeightShift.isotopy, HeightShift.motion, one_mul]
    simp only [lateralShift, one_mul] at hx ⊢
    rw [hx, HeightShift.height_zero (G.in_slab p hp), sub_add_cancel]
  · intro p hp
    change HeightShift.height (1*(u*Real.smoothTransition (gap p/δ))) p.2.2 = _
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (bound p hp)), mul_one, one_mul]

end LateralPlacement

namespace RibbonSurface

theorem core_height_mem_Ioo {G : RibbonSurface k l} {p : G.CorePoint}
    (hp : G.InteriorParameter p) : (G.location p).2 ∈ Ioo 0 1 := by
  obtain ⟨r,z⟩ := p
  cases r with
  | inr a => exact G.annulus_interior a ⟨(z.val,1/2),⟨⟨z.property.1,z.property.2.le⟩,by norm_num⟩,rfl⟩
  | inl b =>
    let q := (G.band b).param (1/2,z.val)
    have hz : (1/2,z.val) ∈ unitSquare := ⟨by norm_num,z.property⟩
    have hq : q ∈ (G.band b).support := ⟨_,hz,rfl⟩
    have hs : q ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hq⟩))
    have interior : ¬ (q.2.2 = 0 ∨ q.2.2 = 1) := by
      intro he
      obtain ⟨b',e,hb',_⟩ := G.exists_free_base hs he
      have hb : b = b' := by
        by_contra ne
        exact disjoint_left.mp (G.disjoint_bands ne) hq ((G.band b').base_subset_support e hb')
      subst b'
      obtain ⟨x,hx,hp'⟩ := hb'
      have hxe : (x,e.coordinate) ∈ unitSquare := ⟨hx,by cases e <;> norm_num [Base.coordinate]⟩
      have h := congrArg Prod.snd ((G.band b).embedding hxe hz hp')
      change z.val ∈ Ioo 0 1 at hp
      cases e
      · exact hp.1.ne h
      · exact hp.2.ne h.symm
    exact ⟨(G.in_slab _ hs).1.lt_of_ne (fun h ↦ interior (.inl h.symm)),
      (G.in_slab _ hs).2.lt_of_ne (fun h ↦ interior (.inr h))⟩

end RibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {H : ColoredRibbonSurface C u v}

theorem StandardProjection.Event.heights_interior (D : StandardProjection G)
    {e : Event G} (he : e.Occurs) : e.lower D ∈ Ioo 0 1 ∧ e.upper D ∈ Ioo 0 1 := by
  cases e with
  | crossing p q =>
    have h := RibbonSurface.core_height_mem_Ioo (D.interior_crossings p q he).1
    exact ⟨h,h⟩
  | minimum p => exact ⟨RibbonSurface.core_height_mem_Ioo he.1,RibbonSurface.core_height_mem_Ioo he.1⟩
  | maximum p => exact ⟨RibbonSurface.core_height_mem_Ioo he.1,RibbonSurface.core_height_mem_Ioo he.1⟩
  | coupon q =>
    have base (side : Base) : (D.frame q).baseHeight side ∈ Ioo 0 1 := by
      let p := (G.surface.coupon q).param (0,side.coordinate)
      have hp : p ∈ (G.surface.coupon q).base side := ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
      have hi := G.surface.coupon_interior q ((G.surface.coupon q).base_subset_support side hp)
      rw [(D.flat q).2 side] at hp
      exact hp.2.2 ▸ hi
    exact ⟨base .bottom,base .top⟩

/-- Separate the full event intervals of two given generic diagrams by a smooth motion
of the right support. On either support the new height depends only on the old height. -/
theorem LateralPlacement.exists_isotopy_separating_events (P : LateralPlacement G.surface H.surface)
    {D : StandardProjection G} {E : StandardProjection H} (hd : D.IsGeneric) (he : E.IsGeneric) :
    ∃ (k : ℝ) (I : AmbientIsotopy),
      (∀ p ∈ G.surface.support, I.endpoint (lateralShift P.leftShift p) = lateralShift P.leftShift p) ∧
      (∀ p ∈ H.surface.support, (I.endpoint (lateralShift P.rightShift p)).2.2 =
        HeightShift.height k p.2.2) ∧
      ∀ e : Event G, e.Occurs → ∀ f : Event H, f.Occurs → e.upper D < HeightShift.height k (f.lower E) := by
  obtain ⟨k,hk⟩ := HeightShift.exists_separating_height
    (hd.finite.image (fun e ↦ e.upper D)) (he.finite.image (fun f ↦ f.lower E))
    (by rintro _ ⟨e,ho,rfl⟩; exact (e.heights_interior D ho).2)
    (by rintro _ ⟨f,ho,rfl⟩; exact (f.heights_interior E ho).1)
  obtain ⟨I,hI,hH⟩ := P.exists_height_isotopy k
  exact ⟨k,I,hI,hH,fun e ho f hf ↦ hk _ ⟨e,ho,rfl⟩ _ ⟨f,hf,rfl⟩⟩

end

end Turaev94.RibbonGraphs
