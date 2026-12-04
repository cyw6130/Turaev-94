/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BendInterpolation
public import Turaev94.RibbonGraphs.RealizationProofs.OppositeBend
import Turaev94.RibbonGraphs.StripReconstruction.PatchExtension
import Turaev94.RibbonGraphs.StripReconstruction.PatchIsotopy
import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSurface

/-!
# Relative ambient isotopy between the quadratic and literal bends

Extend each small displacement of the interpolating rectangle to space.
The displacement factors through distance in height from the top plane,
so the ambient maps fix that plane even at the band corners. Connectedness
of the time interval composes the local isotopies.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open Set Filter Function CategoryTheory
open scoped Topology ContDiff

private theorem smooth_div_of_zero_near {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ t, g t = 0 → f =ᶠ[𝓝 t] fun _ ↦ 0) :
    ContDiff ℝ ∞ (fun t ↦ f t / g t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases hz : g t = 0
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h t hz] with v hv
    exact (by rw [hv,zero_div])
  · exact hf.contDiffAt.div hg.contDiffAt hz

private noncomputable def xQuot (t : ℝ) :=
  2*((1-crossingTime t)/(1-t) - crossingTime t/t)

private noncomputable def scaleQuot (t : ℝ) :=
  2*(Bend.leftWeight t/(1-t) + Bend.rightWeight t/t) * Bend.inverseWidth t

private theorem smooth_xQuot : ContDiff ℝ ∞ xQuot := by
  have left := smooth_div_of_zero_near (f := fun t ↦ 1-crossingTime t) (contDiff_const.sub contDiff_crossingTime)
    (contDiff_const.sub contDiff_id) (by
      intro t eq
      have ht : t = 1 := (sub_eq_zero.mp eq).symm
      subst t
      filter_upwards [lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)] with v hv
      simp only [crossingTime_top hv.le,sub_self])
  have right := smooth_div_of_zero_near contDiff_crossingTime contDiff_id (by
    intro t eq
    change t = 0 at eq
    subst t
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with v hv
    exact crossingTime_bottom hv.le)
  exact contDiff_const.mul (left.sub right)

private theorem smooth_scaleQuot : ContDiff ℝ ∞ scaleQuot := by
  have L : ContDiff ℝ ∞ Bend.leftWeight := by unfold Bend.leftWeight; fun_prop
  have R : ContDiff ℝ ∞ Bend.rightWeight := by unfold Bend.rightWeight; fun_prop
  have left := smooth_div_of_zero_near L (contDiff_const.sub contDiff_id) (by
    intro t eq
    have ht : t = 1 := (sub_eq_zero.mp eq).symm
    subst t
    filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)] with v hv
    simp only [Bend.leftWeight,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*v-1),sub_self])
  have right := smooth_div_of_zero_near R contDiff_id (by
    intro t eq
    change t = 0 at eq
    subst t
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)] with v hv
    exact Real.smoothTransition.zero_of_nonpos (by linarith))
  exact (contDiff_const.mul (left.add right)).mul Bend.smooth_inverseWidth

private theorem quotients (t : ℝ) :
    depth t*xQuot t = Bend.dirX t - horizontal t ∧
    depth t*scaleQuot t = Bend.inverseWidth t - 1 := by
  by_cases zero : t = 0
  · subst t
    norm_num [depth,Bend.dirX,horizontal_lower (by norm_num : (0:ℝ) ≤ 1/4),Bend.inverseWidth,
      Bend.normalizer_lo (by norm_num : (0:ℝ) ≤ 1/8)]
  by_cases one : t = 1
  · subst t
    norm_num [depth,Bend.dirX,horizontal_upper (by norm_num : (3:ℝ)/4 ≤ 1),Bend.inverseWidth,
      Bend.normalizer_hi (by norm_num : (7:ℝ)/8 ≤ 1)]
  have other : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm one)
  constructor
  · unfold depth xQuot horizontal Bend.dirX
    field_simp
    ring
  · unfold depth scaleQuot Bend.inverseWidth
    field_simp [(Bend.normalizer_pos t).ne']
    unfold Bend.normalizer
    ring

private noncomputable def velocity (a b : ℝ) (p : ℝ × ℝ) : Space :=
  ((xQuot p.2*rayScale b p.2 + rayX a p.2*scaleQuot p.2)/rayScale a p.2, 0,
    -(Bend.inverseWidth p.2-1)/rayScale a p.2)

private theorem velocity_smooth {a : ℝ} (ha : a ∈ Icc 0 1) :
    ContDiff ℝ ∞ (uncurry (velocity a)) := by
  have denom : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ rayScale a y.2.2) :=
    (smooth_rayScale a).comp contDiff_snd.snd
  have scale : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ rayScale y.1 y.2.2) :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (Bend.smooth_inverseWidth.comp contDiff_snd.snd))
  have num := ((smooth_xQuot.comp contDiff_snd.snd).mul scale).add
    (((smooth_rayX a).comp contDiff_snd.snd).mul (smooth_scaleQuot.comp contDiff_snd.snd))
  have nonzero (p : ℝ × ℝ × ℝ) := (rayScale_pos ha p.2.2).ne'
  exact (num.div denom nonzero).prodMk (contDiff_const.prodMk
    (((Bend.smooth_inverseWidth.comp contDiff_snd.snd).sub contDiff_const).neg.div denom nonzero))

private theorem step_formula {a : ℝ} (ha : a ∈ Icc 0 1) (b : ℝ) (p : ℝ × ℝ) :
    bendPath a p + ((b-a)*(1-(bendPath a p).2.2)) • velocity a b p = bendPath b p := by
  obtain ⟨u,t⟩ := p
  obtain ⟨hu,hv⟩ := quotients t
  have key : rayScale b t - rayScale a t = (b-a)*(Bend.inverseWidth t-1) := by unfold rayScale; ring
  have keyX : rayX b t - rayX a t = (b-a)*(Bend.dirX t-horizontal t) := by unfold rayX; ring
  have hN := (rayScale_pos ha t).ne'
  have hx : rayX b t = rayX a t + (b-a)*(depth t*xQuot t) := by rw [hu]; linarith only [keyX]
  have hn : rayScale b t = rayScale a t + (b-a)*(depth t*scaleQuot t) := by rw [hv]; linarith only [key]
  ext <;> dsimp [bendPath,polar,velocity,smul_eq_mul]
  · rw [hx,hn]
    field_simp [hN]
    ring
  · ring
  · rw [hn,← hv]
    field_simp [hN]
    ring

private theorem height_mem {a : ℝ} (ha : a ∈ Icc 0 1) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (bendPath a p).2.2 ∈ Icc (1/2) 1 := by
  have inv : Bend.inverseWidth p.2 ≤ 2 := by
    change (Bend.normalizer _)⁻¹ ≤ 2
    rw [inv_le_comm₀ (Bend.normalizer_pos _) (by norm_num)]
    exact (by norm_num : (2:ℝ)⁻¹ = 1/2) ▸ Bend.normalizer_lower _
  have sc : rayScale a p.2 ≤ 2 := by unfold rayScale; linarith only [ha.2,mul_le_mul_of_nonneg_left inv ha.1]
  have radial : Bend.radial p.1 ∈ Icc 0 (3/5) := by
    unfold Bend.radial
    exact ⟨by linarith only [hp.1.1],by linarith only [hp.1.2]⟩
  have depthBound : depth p.2 ∈ Icc 0 (1/4) :=
    ⟨mul_nonneg hp.2.1 (sub_nonneg.mpr hp.2.2),by unfold depth; nlinarith only [sq_nonneg (p.2-1/2)]⟩
  have rad := mul_nonneg radial.1 (rayScale_pos ha p.2).le
  have bound := mul_le_mul (mul_le_mul radial.2 sc (rayScale_pos ha p.2).le (by norm_num))
    depthBound.2 depthBound.1 (by norm_num)
  change 1-_ ∈ Icc _ _
  exact ⟨by linarith only [bound],sub_le_self _ (mul_nonneg rad depthBound.1)⟩

private theorem near_matching (a : ℝ) (ha : a ∈ Icc 0 1) :
    ∀ᶠ b in 𝓝[Icc (0:ℝ) 1] a, ∃ J : AmbientIsotopy,
      EqOn (J.endpoint ∘ bendPath a) (bendPath b) unitSquare := by
  let R := bendRectangle a ha
  obtain ⟨g,sm,eq⟩ := WidthContraction.exists_rectangle_extension R (velocity a) (velocity_smooth ha)
  obtain ⟨β,cs,cp,_,one⟩ := WidthContraction.exists_smooth_plateau R.isCompact_support
    isOpen_univ (subset_univ _)
  let F (h : ℝ) (x : Space) := x +
    (h*(1-x.2.2)*Real.smoothTransition (2*x.2.2)*β x) • g (a+h) x
  have sf : ContDiff ℝ ∞ (uncurry F) := by
    have ext : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ g (a+p.1) p.2) :=
      sm.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
    unfold F uncurry
    fun_prop
  have planes (h : ℝ) (x : Space) (hx : x.2.2 = 0 ∨ x.2.2 = 1) : F h x = x := by
    rcases hx with hz | hz <;> simp [F,hz]
  have small := WidthContraction.eventually_exists_of_compact_family sf cp planes
    (fun h x hx ↦ by simp [F,image_eq_zero_of_notMem_tsupport hx])
    (show F 0 = id by funext x; simp [F])
  have sub : Tendsto (fun b : ℝ ↦ b-a) (𝓝[Icc (0:ℝ) 1] a) (𝓝 0) := by
    have cont : Continuous (fun b : ℝ ↦ b-a) := continuous_id.sub continuous_const
    have h : Tendsto (fun b : ℝ ↦ b-a) (𝓝[Icc (0:ℝ) 1] a) (𝓝 (a-a)) :=
      cont.continuousWithinAt
    simpa only [sub_self] using h
  filter_upwards [sub.eventually small,self_mem_nhdsWithin] with b hm hb
  obtain ⟨J,hJ,_⟩ := hm
  refine ⟨J,fun p hp ↦ ?_⟩
  have inR : bendPath a p ∈ R.support := ⟨p,hp,rfl⟩
  have plateau := (one _ inR).self_of_nhds
  have cut := Real.smoothTransition.one_of_one_le (by linarith only [(height_mem ha hp).1] :
    1 ≤ 2*(bendPath a p).2.2)
  change J.endpoint (bendPath a p) = _
  rw [hJ]
  dsimp only [F]
  rw [cut,plateau,mul_one,mul_one,show a+(b-a) = b by ring]
  rw [show g b (bendPath a p) = velocity a b p from eq b hb p hp]
  exact step_formula ha b p

/-- One relative ambient isotopy identifies the parametrized quadratic cup
with the parametrized literal cup. -/
theorem exists_isotopy_cup_chart :
    ∃ J : AmbientIsotopy, EqOn (J.endpoint ∘ point 1 1) (Bend.param 1 1) unitSquare := by
  let R (a b : ℝ) := ∃ J : AmbientIsotopy, EqOn (J.endpoint ∘ bendPath a) (bendPath b) unitSquare
  have h := isPreconnected_Icc.induction₂' R (fun a ha ↦ by
    filter_upwards [near_matching a ha] with b hb
    obtain ⟨J,m⟩ := hb
    refine ⟨⟨J,m⟩,J.symm,fun p hp ↦ ?_⟩
    change J.backward (1,bendPath b p) = _
    rw [← m hp]
    exact J.left_inv 1 ⟨zero_le_one,le_rfl⟩ _ ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans (height_mem ha hp).1,
      (height_mem ha hp).2⟩) (fun _ _ _ _ _ _ ⟨I,m⟩ ⟨J,n⟩ ↦
        ⟨I.trans J,fun p hp ↦ (congrArg J.endpoint (m hp)).trans (n hp)⟩)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [R,funext bendPath_zero,funext bendPath_one] using h

private theorem reflect_slab {p : Space} (hp : p ∈ slab) : Bend.reflect p ∈ slab :=
  ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

private def reflected (I : AmbientIsotopy) : AmbientIsotopy where
  forward q := Bend.reflect (I.forward (q.1,Bend.reflect q.2))
  backward q := Bend.reflect (I.backward (q.1,Bend.reflect q.2))
  smooth := by unfold Bend.reflect; have h := I.smooth; fun_prop
  smooth_inv := by unfold Bend.reflect; have h := I.smooth_inv; fun_prop
  maps_slab t ht _ hp := reflect_slab (I.maps_slab t ht (reflect_slab hp))
  inv_maps_slab t ht _ hp := reflect_slab (I.inv_maps_slab t ht (reflect_slab hp))
  left_inv t ht p hp := by rw [Bend.reflect_reflect,I.left_inv t ht _ (reflect_slab hp),Bend.reflect_reflect]
  right_inv t ht p hp := by rw [Bend.reflect_reflect,I.right_inv t ht _ (reflect_slab hp),Bend.reflect_reflect]
  start p hp := by rw [I.start _ (reflect_slab hp),Bend.reflect_reflect]
  fixed t ht p hp := by
    have h : (Bend.reflect p).2.2 = 0 ∨ (Bend.reflect p).2.2 = 1 :=
      hp.elim (fun eq ↦ .inr (by simp [Bend.reflect,eq])) (fun eq ↦ .inl (by simp [Bend.reflect,eq]))
    rw [I.fixed t ht _ h,Bend.reflect_reflect]

/-- Reflecting the relative cup isotopy in the midplane gives the cap isotopy. -/
theorem exists_isotopy_cap_chart :
    ∃ J : AmbientIsotopy, EqOn (J.endpoint ∘ point (-1) 0) (Bend.param (-1) 0) unitSquare := by
  obtain ⟨I,h⟩ := exists_isotopy_cup_chart
  refine ⟨reflected I,fun p hp ↦ ?_⟩
  change Bend.reflect (I.endpoint (Bend.reflect (point (-1) 0 p))) = _
  rw [← reflect_point,Bend.reflect_reflect,show I.endpoint (point 1 1 p) = _ from h hp]
  exact Bend.reflect_param _ _

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Matching parametrized bands with their directions and colors gives a colored
ambient isotopy for surfaces consisting entirely of bands. -/
theorem _root_.Turaev94.RibbonGraphs.ambientIsotopic_of_band_charts {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
    (emptyG : G.surface.coupons = 0 ∧ G.surface.annuli = 0)
    (emptyH : H.surface.coupons = 0 ∧ H.surface.annuli = 0)
    (J : AmbientIsotopy) (bands : Fin G.surface.bands ≃ Fin H.surface.bands)
    (chart : ∀ i, EqOn (J.endpoint ∘ (G.surface.band i).param) (H.surface.band (bands i)).param unitSquare)
    (start : ∀ i, (G.surface.band i).start = (H.surface.band (bands i)).start)
    (color : ∀ i, G.bandColor i = H.bandColor (bands i)) : AmbientIsotopic G H := by
  let : IsEmpty (Fin G.surface.coupons) := emptyG.1 ▸ Fin.isEmpty
  let : IsEmpty (Fin H.surface.coupons) := emptyH.1 ▸ Fin.isEmpty
  let : IsEmpty (Fin G.surface.annuli) := emptyG.2 ▸ Fin.isEmpty
  let : IsEmpty (Fin H.surface.annuli) := emptyH.2 ▸ Fin.isEmpty
  exact ⟨J,⟨{
    bands := bands
    annuli := Equiv.equivOfIsEmpty _ _
    coupons := Equiv.equivOfIsEmpty _ _
    band_surface := fun i ↦ J.image_orientedSupport
      (fun x hx ↦ G.surface.in_slab x (.inl (.inl (mem_iUnion.mpr ⟨i,hx⟩)))) (chart i)
    band_bases := fun i ↦ ⟨Equiv.refl _,start i,SmoothPatch.image_base_of_endpoint (chart i)⟩
    band_color := color
    annulus_surface := isEmptyElim
    annulus_direction := isEmptyElim
    annulus_color := isEmptyElim
    coupon_surface := isEmptyElim
    coupon_bases := isEmptyElim
    coupon_attachments := isEmptyElim
    coupon_boundary := isEmptyElim
    coupon_color := isEmptyElim }⟩⟩

/-- The positive quadratic cup is relatively ambient isotopic to the literal cup. -/
theorem ambientIsotopic_cup (V : C) :
    AmbientIsotopic (coloredCup V).val (Bend.coloredCup V .bottom).val := by
  obtain ⟨J,h⟩ := exists_isotopy_cup_chart
  exact ambientIsotopic_of_band_charts ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ J (Equiv.refl _) (fun _ ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The positive quadratic cap is relatively ambient isotopic to the literal cap. -/
theorem ambientIsotopic_cap (V : C) :
    AmbientIsotopic (coloredCap V).val (Bend.coloredCap V .top).val := by
  obtain ⟨J,h⟩ := exists_isotopy_cap_chart
  exact ambientIsotopic_of_band_charts ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ J (Equiv.refl _) (fun _ ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The oppositely oriented quadratic cup is relatively ambient isotopic to the literal cup. -/
theorem ambientIsotopic_cupNeg (V : C) :
    AmbientIsotopic (coloredCupNeg V).val (Bend.coloredCup V .top).val := by
  obtain ⟨J,h⟩ := exists_isotopy_cup_chart
  exact ambientIsotopic_of_band_charts ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ J (Equiv.refl _) (fun _ ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The oppositely oriented quadratic cap is relatively ambient isotopic to the literal cap. -/
theorem ambientIsotopic_capNeg (V : C) :
    AmbientIsotopic (coloredCapNeg V).val (Bend.coloredCap V .bottom).val := by
  obtain ⟨J,h⟩ := exists_isotopy_cap_chart
  exact ambientIsotopic_of_band_charts ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ J (Equiv.refl _) (fun _ ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)

end Turaev94.RibbonGraphs.QuadraticBend
