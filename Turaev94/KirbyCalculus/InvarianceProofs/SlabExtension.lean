/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Extending a slab isotopy along compact interior data

Use height coordinates identifying all of Euclidean space with the open slab.
The coordinate change is the identity throughout a prescribed interior height
interval. Conjugation then realizes the slab motion on any compact interior
set and its endpoint image.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Real Function Filter Topology
open scoped ContDiff

noncomputable section

private def pole (δ x : ℝ) := smoothTransition (2 - 2*x/δ) / x
private def stretch (δ x : ℝ) := x + pole δ (1-x) - pole δ x

private theorem smooth_pole (δ : ℝ) {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (pole δ) x :=
  ((smoothTransition.contDiffAt).comp x (by fun_prop)).div contDiffAt_id hx

private theorem smooth_stretch (δ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (stretch δ) x :=
  (contDiffAt_id.add ((smooth_pole δ (sub_pos.mpr hx.2).ne').comp x (by fun_prop))).sub
    (smooth_pole δ hx.1.ne')

private theorem deriv_pole_nonpos {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    deriv (pole δ) x ≤ 0 := by
  have inner := (hasDerivAt_const x (2 : ℝ)).sub (((hasDerivAt_id x).const_mul 2).div_const δ)
  have h := ((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x inner).div (hasDerivAt_id x) hx.ne').deriv
  change deriv (pole δ) x = _ at h
  rw [h]
  simp only [mul_one, zero_sub]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have pos := smoothTransition.monotone.deriv_nonneg (x := 2 - 2*x/δ)
  have nonneg := smoothTransition.nonneg (2 - 2*x/δ)
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos pos (neg_nonpos.mpr (div_nonneg (by norm_num) hδ.le))) hx.le).trans nonneg)

private theorem deriv_stretch_pos {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv (stretch δ) x := by
  have diff (z : ℝ) (hz : z ≠ 0) := ((smooth_pole δ hz).differentiableAt (by simp)).hasDerivAt
  have d := ((hasDerivAt_id x).add ((diff _ (sub_pos.mpr hx.2).ne').comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)))).sub (diff _ hx.1.ne')
  change 0 < deriv (fun x ↦ x + pole δ (1-x) - pole δ x) x
  change 0 < deriv (id + pole δ ∘ HSub.hSub (1 : ℝ) - pole δ) x
  rw [d.deriv]
  linarith [deriv_pole_nonpos hδ hx.1,deriv_pole_nonpos hδ (sub_pos.mpr hx.2)]

private theorem exists_height_coordinates {δ : ℝ} (hδ : 0 < δ) (half : δ < 1/2) :
    ∃ (f g : ℝ → ℝ), ContDiff ℝ ∞ f ∧ (∀ z ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ g z) ∧
      (∀ z, f z ∈ Ioo (0 : ℝ) 1) ∧ LeftInverse g f ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, f (g z) = z) ∧ ∀ z ∈ Icc δ (1-δ), f z = z ∧ g z = z := by
  let g := stretch δ
  have smooth {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ g x := smooth_stretch δ hx
  have inc : StrictMonoOn g (Ioo (0 : ℝ) 1) := strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun x hx ↦ (smooth hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ deriv_stretch_pos hδ (interior_subset hx))
  have surj (y : ℝ) : ∃ x ∈ Ioo (0 : ℝ) 1, g x = y := by
    let t := min (δ/2) (1 / (|y|+2))
    have den : 0 < |y|+2 := by positivity
    have ht : 0 < t := lt_min (half_pos hδ) (one_div_pos.mpr den)
    have tδ : t ≤ δ/2 := min_le_left .. 
    have t₁ : t ≤ 1/(|y|+2) := min_le_right ..
    have le : |y|+2 ≤ 1/t := by
      rw [le_div_iff₀ ht,mul_comm]
      exact (le_div_iff₀ den).1 t₁
    have low : pole δ t = 1/t := by
      unfold pole
      rw [smoothTransition.one_of_one_le]
      linarith [(div_le_one hδ).2 (show 2*t ≤ δ by linarith)]
    have high : pole δ (1-t) = 0 := by
      unfold pole
      rw [smoothTransition.zero_of_nonpos,zero_div]
      linarith [(le_div_iff₀ hδ).2 (show 2*δ ≤ 2*(1-t) by linarith)]
    have g₀ : g t = t-1/t := by simp only [g,stretch,low,high,add_zero]
    have g₁ : g (1-t) = 1-t+1/t := by simp only [g,stretch,sub_sub_cancel,low,high,sub_zero]
    have sub : Icc t (1-t) ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦
      ⟨ht.trans_le hz.1,hz.2.trans_lt (by linarith)⟩
    obtain ⟨x,hx,h⟩ := intermediate_value_Icc (show t ≤ 1-t by linarith)
      (f := g) (fun z hz ↦ (smooth (sub hz)).continuousAt.continuousWithinAt)
      (show y ∈ Icc (g t) (g (1-t)) by
        rw [g₀,g₁]
        constructor <;> linarith [le_abs_self y,neg_abs_le y])
    exact ⟨x,sub hx,h⟩
  choose f inside right using surj
  have left (x) (hx : x ∈ Ioo (0 : ℝ) 1) : f (g x) = x :=
    inc.injOn (inside _) hx (right _)
  refine ⟨f,g,contDiff_iff_contDiffAt.mpr ?_,fun _ hx ↦ smooth hx,inside,right,left,?_⟩
  · intro y
    let x := f y
    have hx := inside y
    have gx : g x = y := right y
    have h := smooth hx
    have dg := (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (deriv_stretch_pos hδ hx).ne'
    let inv := h.localInverse dg (by simp)
    have hi : ContDiffAt ℝ ∞ inv (g x) := h.to_localInverse dg (by simp)
    have strict := h.hasStrictFDerivAt dg (by simp)
    have eq : ∀ᶠ z in 𝓝 (g x), g (inv z) = z := strict.eventually_right_inverse
    have atx : inv (g x) = x := strict.localInverse_apply_image
    have into : ∀ᶠ z in 𝓝 (g x), inv z ∈ Ioo (0 : ℝ) 1 :=
      hi.continuousAt.eventually (isOpen_Ioo.mem_nhds (atx.symm ▸ hx))
    rw [← gx]
    apply hi.congr_of_eventuallyEq
    filter_upwards [into,eq] with z hz he
    exact inc.injOn (inside z) hz ((right z).trans he.symm)
  · intro z hz
    have zero (x : ℝ) (hx : δ ≤ x) : pole δ x = 0 := by
      unfold pole
      rw [smoothTransition.zero_of_nonpos,zero_div]
      linarith [(le_div_iff₀ hδ).2 (show 2*δ ≤ 2*x by linarith)]
    have eq : g z = z := by simp [g,stretch,zero z hz.1,zero (1-z) (by linarith [hz.2])]
    have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hδ.trans_le hz.1,hz.2.trans_lt (by linarith)⟩
    exact ⟨by simpa only [eq] using left z hz',eq⟩

private theorem interior_image (I : AmbientIsotopy) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : Space} (hx : x.2.2 ∈ Ioo (0 : ℝ) 1) :
    (I.forward (t,x)).2.2 ∈ Ioo (0 : ℝ) 1 := by
  let y := I.forward (t,x)
  have hs := I.maps_slab t ht (Ioo_subset_Icc_self hx : x ∈ slab)
  have boundary (he : y.2.2 = 0 ∨ y.2.2 = 1) : False := by
    have eq : I.forward (t,y) = I.forward (t,x) := I.fixed t ht y he
    have inv : y = x := (I.left_inv t ht y hs).symm.trans
      ((congrArg (fun z ↦ I.backward (t,z)) eq).trans (I.left_inv t ht x (Ioo_subset_Icc_self hx)))
    exact (inv ▸ he).elim hx.1.ne' hx.2.ne
  exact ⟨lt_of_le_of_ne hs.1 (fun he ↦ boundary (Or.inl he.symm)),
    lt_of_le_of_ne hs.2 (fun he ↦ boundary (Or.inr he))⟩

private def heightMap (f : ℝ → ℝ) (x : Space) : Space := (x.1,x.2.1,f x.2.2)

/-- On every compact subset of the open slab, the endpoint of a slab isotopy
agrees with the endpoint of a smooth ambient isotopy of Euclidean space. -/
theorem _root_.Turaev94.RibbonGraphs.AmbientIsotopy.exists_spaceIsotopy_eqOn
    (I : AmbientIsotopy) {S : Set Space} (compact : IsCompact S)
    (inside : ∀ p ∈ S, p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ J : SpaceIsotopy, EqOn (fun p ↦ J.forward (1,p)) I.endpoint S := by
  let K := S ∪ I.endpoint '' S
  have hc : IsCompact K := compact.union (compact.image I.differentiable_endpoint.continuous)
  have hK : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1 := by
    rintro p (h|⟨q,hq,rfl⟩)
    · exact inside p h
    · exact interior_image I ⟨zero_le_one,le_rfl⟩ (inside q hq)
  obtain ⟨δ,hδ,half,margin⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ p ∈ K, p.2.2 ∈ Icc δ (1-δ) := by
    by_cases ne : K.Nonempty
    · have cont : ContinuousOn (fun p : Space ↦ p.2.2) K := continuous_snd.snd.continuousOn
      obtain ⟨a,ha,lo⟩ := hc.exists_isMinOn ne cont
      obtain ⟨b,hb,hi⟩ := hc.exists_isMaxOn ne cont
      let δ := min (1/4 : ℝ) (min a.2.2 (1-b.2.2))
      have h₁ : δ ≤ a.2.2 := (min_le_right ..).trans (min_le_left ..)
      have h₂ : δ ≤ 1-b.2.2 := (min_le_right ..).trans (min_le_right ..)
      refine ⟨δ,lt_min (by norm_num) (lt_min (hK a ha).1 (sub_pos.mpr (hK b hb).2)),
        (min_le_left ..).trans_lt (by norm_num),fun x hx ↦ ⟨h₁.trans (lo hx),?_⟩⟩
      linarith [show x.2.2 ≤ b.2.2 from hi hx]
    · exact ⟨1/4,by norm_num,by norm_num,fun p hp ↦ (ne ⟨p,hp⟩).elim⟩
  obtain ⟨f,g,hf,hg,range_f,gf,fg,stay⟩ := exists_height_coordinates hδ half
  let move (U : AmbientIsotopy) (p : ℝ × Space) :=
    heightMap g (U.forward (smoothTransition p.1,heightMap f p.2))
  have inner (p : Space) : (heightMap f p).2.2 ∈ Ioo (0 : ℝ) 1 := range_f _
  have time (t : ℝ) : smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have invAll (p : Space) : heightMap g (heightMap f p) = p :=
    Prod.ext rfl (Prod.ext rfl (gf _))
  have invSlab {p : Space} (hp : p.2.2 ∈ Ioo (0 : ℝ) 1) : heightMap f (heightMap g p) = p :=
    Prod.ext rfl (Prod.ext rfl (fg _ hp))
  have smooth (U : AmbientIsotopy) : ContDiff ℝ ∞ (move U) := by
    have chart : ContDiff ℝ ∞ (heightMap f) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hf.comp contDiff_snd.snd))
    have motion := U.smooth.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
      (chart.comp contDiff_snd))
    refine contDiff_iff_contDiffAt.mpr fun p ↦ motion.fst.contDiffAt.prodMk
      (motion.snd.fst.contDiffAt.prodMk (?_ : ContDiffAt ℝ ∞ _ p))
    exact (hg _ (interior_image U (time _) (inner p.2))).comp p motion.snd.snd.contDiffAt
  let J : SpaceIsotopy := {
    forward := move I
    backward := move I.symm
    smooth := smooth I
    smooth_inv := smooth I.symm
    left_inv t _ p := by
      simp only [move,invSlab (interior_image I (time t) (inner p))]
      exact (congrArg (heightMap g) (I.left_inv _ (time t) _ (Ioo_subset_Icc_self (inner p)))).trans
        (invAll p)
    right_inv t _ p := by
      simp only [move,invSlab (interior_image I.symm (time t) (inner p))]
      exact (congrArg (heightMap g) (I.right_inv _ (time t) _ (Ioo_subset_Icc_self (inner p)))).trans
        (invAll p)
    start p := by
      simp only [move,smoothTransition.zero,I.start _ (Ioo_subset_Icc_self (inner p)),invAll] }
  refine ⟨J,fun p hp ↦ ?_⟩
  have first : heightMap f p = p := Prod.ext rfl (Prod.ext rfl (stay _ (margin p (Or.inl hp))).1)
  have last := (stay _ (margin _ (Or.inr (mem_image_of_mem I.endpoint hp)))).2
  change heightMap g (I.forward (smoothTransition 1,heightMap f p)) = I.endpoint p
  rw [smoothTransition.one,first]
  exact Prod.ext rfl (Prod.ext rfl last)

end
end Turaev94.KirbyCalculus
