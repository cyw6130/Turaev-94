/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlFraming
public import Turaev94.RibbonGraphs.Bend

/-!
# A blackboard-framed representative of the integral twist

The displaced band inherits its two free bases, direction and color from the helicoid.
Its middle is compact and stays strictly between the boundary planes, so the vertical
ends give full product collars on the image. The explicit ambient motion matches the
oriented supports and realizes the equality of tangle classes.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set CategoryTheory
open scoped ContDiff

noncomputable section

theorem param_eq_comp (n : ℤ) (R : ℝ) :
    param n R = (isotopy n R).endpoint ∘ Twist.param n := funext fun p ↦ (endpoint_param n R p).symm

theorem smooth_param (n : ℤ) (R : ℝ) : ContDiff ℝ ∞ (param n R) := by
  rw [param_eq_comp]
  exact ((isotopy n R).smooth.comp (contDiff_const.prodMk contDiff_id)).comp (Twist.smooth_param n)

/-- The directed rectangular band transported by the curl motion. -/
def band (n : ℤ) (R : ℝ) (dir : Base) : Band where
  param := param n R
  start := dir
  smooth := smooth_param n R
  immersion p hp := by
    rw [param_eq_comp, fderiv_comp p ((isotopy n R).differentiable_endpoint _)
      ((Twist.smooth_param n).differentiable (by decide) _)]
    exact ((isotopy n R).fderiv_endpoint_injective (show Twist.param n p ∈ slab from hp.2)).comp
      ((Twist.band n dir).immersion p hp)
  embedding := by
    intro p hp q hq h
    rw [param_eq_comp] at h
    exact (Twist.band n dir).embedding hp hq ((isotopy n R).leftInvOn_endpoint.injOn
      (show Twist.param n p ∈ slab from hp.2) (show Twist.param n q ∈ slab from hq.2) h)

theorem band_support (n : ℤ) (R : ℝ) (dir : Base) :
    (band n R dir).support = (isotopy n R).endpoint '' (Twist.band n dir).support := by
  change param n R '' unitSquare = (isotopy n R).endpoint '' (Twist.param n '' unitSquare)
  rw [param_eq_comp, image_comp]

theorem band_base (n : ℤ) (R : ℝ) (dir e : Base) :
    (band n R dir).base e = standardInterval (0 : Fin 1) e.coordinate := by
  rw [← SmoothPatch.image_base_of_endpoint (I := isotopy n R) (P := (Twist.band n dir).toSmoothPatch)
    (Q := (band n R dir).toSmoothPatch) (fun p _ ↦ endpoint_param n R p) e, Twist.base_eq]
  apply EqOn.image_eq_self
  intro p hp
  apply (isotopy n R).fixed 1 ⟨zero_le_one,le_rfl⟩
  cases e
  · exact Or.inl hp.2.2
  · exact Or.inr hp.2.2

private theorem param_eq_on_collars (n : ℤ) (R : ℝ) (p : ℝ × ℝ) (hz : p.2 ∈ Icc 0 1)
    (h : p.2 ≤ 1/4 ∨ 3/4 ≤ p.2) : param n R p = Twist.param n p := by
  obtain ⟨hc,hs⟩ := Twist.boundary_angle n h
  simp [param, Twist.param,hc,hs,HeightShift.height_zero hz]
  ring

private theorem interior_margin (n : ℤ) (R : ℝ) : ∃ d : ℝ, 0 < d ∧
    ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (1/4:ℝ) (3/4), d ≤ (param n R p).2.2 ∧ d ≤ 1-(param n R p).2.2 := by
  have hc : Continuous (fun p ↦ (param n R p).2.2) := (smooth_param n R).continuous.snd.snd
  have hm (p : ℝ × ℝ) (h : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (1/4:ℝ) (3/4)) :
      0 < (param n R p).2.2 ∧ 0 < 1-(param n R p).2.2 := by
    let k := (n:ℝ)*((R+Twist.radius p)*Twist.sine n p.2)
    have ho := HeightShift.strictMonoOn_height k
    have hz : p.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [h.2.1],by linarith [h.2.2]⟩
    have h₀ := ho (left_mem_Icc.mpr zero_le_one) hz (show 0 < p.2 by linarith [h.2.1])
    have h₁ := ho hz (right_mem_Icc.mpr zero_le_one) (show p.2 < 1 by linarith [h.2.2])
    rw [HeightShift.height_boundary k (.inl rfl)] at h₀
    rw [HeightShift.height_boundary k (.inr rfl)] at h₁
    exact ⟨h₀,sub_pos.mpr h₁⟩
  obtain ⟨a,ha,lo⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hc.continuousOn
    (fun p hp ↦ (hm p hp).1)
  obtain ⟨b,hb,hi⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    (continuous_const.sub hc).continuousOn (fun p hp ↦ (hm p hp).2)
  exact ⟨min a b,lt_min ha hb,fun p hp ↦ ⟨(min_le_left ..).trans (lo p hp),(min_le_right ..).trans (hi p hp)⟩⟩

private theorem collar (n : ℤ) (R : ℝ) (dir : Base) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ p : Space, p.2.2 ∈ Icc 0 δ ∨ p.2.2 ∈ Icc (1-δ) 1 →
        (p ∈ (band n R dir).support ↔ ∃ i : Fin 1, p ∈ standardInterval i p.2.2) := by
  obtain ⟨d,hd,hm⟩ := interior_margin n R
  let δ := min (1/4) (d/2)
  have hd' : δ < d := (min_le_right ..).trans_lt (half_lt_self hd)
  have hq : δ ≤ 1/4 := min_le_left ..
  refine ⟨δ,lt_min (by norm_num) (half_pos hd),hq.trans_lt (by norm_num),?_⟩
  intro p hp
  have outer : p.2.2 ≤ 1/4 ∨ 3/4 ≤ p.2.2 := hp.imp (fun h ↦ h.2.trans hq) (fun h ↦ by linarith [h.1])
  have hz : p.2.2 ∈ Icc 0 1 := by rcases hp with h|h <;> constructor <;> linarith [h.1,h.2]
  have heq : p ∈ (band n R dir).support ↔ p ∈ (Twist.band n dir).support := by
    constructor
    · rintro ⟨q,hq',rfl⟩
      have out : q.2 ≤ 1/4 ∨ 3/4 ≤ q.2 := by
        by_contra! hn
        have h := hm q ⟨hq'.1,hn.1.le,hn.2.le⟩
        rcases hp with h'|h' <;> change (param n R q).2.2 ∈ Icc _ _ at h' <;> linarith [h'.1,h'.2,h.1,h.2]
      exact ⟨q,hq',(param_eq_on_collars n R q hq'.2 out).symm⟩
    · rintro ⟨q,hq',rfl⟩
      exact ⟨q,hq',param_eq_on_collars n R q hq'.2 outer⟩
  rw [heq,Twist.mem_collar n dir p outer,mem_verticalBand_iff]
  exact ⟨fun h ↦ ⟨0,h.1⟩,fun ⟨i,hi⟩ ↦ ⟨(Subsingleton.elim i 0) ▸ hi,hz⟩⟩

theorem isBlackboard_band {n : ℤ} {R : ℝ} (dir : Base)
    (hr : ∀ p ∈ unitSquare, 0 < Twist.cosine n p.2 + (R+Twist.radius p)*radialSpeed n p.2) :
    (band n R dir).IsBlackboard := by
  intro p hp
  change 0 < pictureArea (picture (fderiv ℝ (param n R) p (1,0))) (picture (fderiv ℝ (param n R) p (0,1)))
  rw [pictureArea_param n R hp]
  apply mul_pos _ (hr p hp)
  apply div_pos _ (by norm_num)
  apply div_pos (Real.exp_pos _) (sq_pos_of_pos _)
  rcases eq_or_lt_of_le hp.2.1 with h|h
  · simp [← h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) h) (sub_nonneg.mpr hp.2.2)

theorem in_slab_of_mem_band {n : ℤ} {R : ℝ} {dir : Base} {p : Space}
    (hp : p ∈ (band n R dir).support) : p ∈ slab := by
  obtain ⟨q,hq,rfl⟩ := hp
  exact HeightShift.height_mem _ hq.2

/-- The one-band surface with the induced orientation and the two original free bases. -/
def surface (n : ℤ) (R : ℝ) (dir : Base) (hb : (band n R dir).IsBlackboard) :
    RibbonSurface 1 1 where
  toRibbonPieces := Bend.pieces (band n R dir)
  arity q := q.elim0
  ends := verticalEnds 1
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by
    change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases e <;> exact band_base n R dir _
  disjoint_bands := fun i j h ↦ (h (Subsingleton.elim (α := Fin 1) i j)).elim
  disjoint_annuli a := a.elim0
  disjoint_coupons q := q.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p hp := in_slab_of_mem_band (Bend.pieces_support _ ▸ hp)
  smooth_seams p hp := by
    let I := isotopy n R
    let g := Twist.sheet n ∘ I.symm.endpoint
    have hg : ContDiff ℝ ∞ g :=
      (Twist.smooth_sheet n).comp (I.symm.smooth.comp (contDiff_const.prodMk contDiff_id))
    refine ⟨univ,g,isOpen_univ,trivial,hg,?_,?_⟩
    · rw [show fderiv ℝ g p = _ from fderiv_comp p ((Twist.smooth_sheet n).differentiable
        (by decide) _) (I.symm.differentiable_endpoint p)]
      intro hz
      apply Twist.sheet_regular n (I.symm.endpoint p)
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨v,rfl⟩ := I.symm.fderiv_endpoint_surjective (in_slab_of_mem_band
        (Bend.pieces_support _ ▸ hp)) w
      exact DFunLike.congr_fun hz v
    · rintro x ⟨_,hx⟩
      rw [Bend.pieces_support,band_support] at hx
      obtain ⟨q,hq,rfl⟩ := hx
      have hq' : q ∈ slab := by obtain ⟨v,hv,rfl⟩ := hq; exact hv.2
      change Twist.sheet n (I.symm.endpoint (I.endpoint q)) = 0
      rw [I.leftInvOn_endpoint hq']
      exact Twist.sheet_zero n dir hq
  orientation := by
    refine ⟨fun _ ↦ (0,-1,0),continuousOn_const,?_,fun a ↦ a.elim0,fun q ↦ q.elim0,
      fun p _ _ ↦ by norm_num [orientedVolume]⟩
    intro _ p hp
    simpa [orientedVolume, pictureArea, picture] using hb p hp
  collars := by
    obtain ⟨δ,hδ,hδ',h⟩ := collar n R dir
    exact ⟨δ,hδ,hδ',fun p hp ↦ (congrArg (p ∈ ·) (Bend.pieces_support _)).to_iff.trans (h p (.inl hp)),
      fun p hp ↦ (congrArg (p ∈ ·) (Bend.pieces_support _)).to_iff.trans (h p (.inr hp))⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The blackboard representative with its directed core labeled by the given signed color. -/
def coloredTangle (n : ℤ) (R : ℝ) (a : SignedColor C) (hb : (band n R (strandStart a)).IsBlackboard) :
    ColoredRibbonTangle C [a] [a] :=
  ⟨{ (Twist.coloredTangle n a).val with surface := surface n R (strandStart a) hb },rfl⟩

theorem ambientIsotopic_coloredTangle (n : ℤ) (R : ℝ) (a : SignedColor C)
    (hb : (band n R (strandStart a)).IsBlackboard) :
    AmbientIsotopic (Twist.coloredTangle n a).val (coloredTangle n R a hb).val := by
  let I := isotopy n R
  have hq : (Twist.band n (strandStart a)).support ⊆ slab := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp.2
  have he : EqOn (I.endpoint ∘ (Twist.band n (strandStart a)).param)
      (band n R (strandStart a)).param unitSquare := fun p _ ↦ endpoint_param n R p
  refine ⟨I, ⟨{
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_surface := fun _ ↦ I.image_orientedSupport hq he
    band_bases := fun _ ↦ ⟨Equiv.refl _,rfl,fun e ↦ SmoothPatch.image_base_of_endpoint he e⟩
    band_color := fun _ ↦ rfl
    annulus_surface := fun i ↦ i.elim0
    annulus_direction := fun i ↦ i.elim0
    annulus_color := fun i ↦ i.elim0
    coupon_surface := fun q ↦ q.elim0
    coupon_bases := fun q ↦ q.elim0
    coupon_attachments := fun q ↦ q.elim0
    coupon_boundary := fun q ↦ q.elim0
    coupon_color := fun q ↦ q.elim0 }⟩⟩

/-- Every integral helicoid has an ambient-isotopic coupon-free one-band representative
whose picture chart is orientation-preserving on the entire parameter square. -/
theorem exists_blackboard_tangle (n : ℤ) (a : SignedColor C) :
    ∃ H : ColoredRibbonTangle C [a] [a], AmbientIsotopic (Twist.coloredTangle n a).val H.val ∧
      ∀ b, (H.val.surface.band b).IsBlackboard := by
  obtain ⟨R,hr⟩ := exists_radius n
  have hb := isBlackboard_band (strandStart a) hr
  exact ⟨coloredTangle n R a hb,ambientIsotopic_coloredTangle n R a hb,fun _ ↦ hb⟩

end

end Turaev94.RibbonGraphs.Curl
