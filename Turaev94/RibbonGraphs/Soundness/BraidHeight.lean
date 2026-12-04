/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BraidStrips
public import Turaev94.RibbonGraphs.RealizationProofs.DrawnSurface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changing the time coordinate of a horizontal braid

A smooth increasing change of height moves event levels while preserving
both boundary planes. Linear interpolation in the height coordinate gives
the ambient motion. The inverse function theorem gives a jointly smooth
inverse in space and time.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped Topology ContDiff

noncomputable section

/-- A smooth orientation-preserving change of height in the slab, extended to the line. -/
structure BraidHeight where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  positive : ∀ z, 0 < deriv toFun z
  zero : toFun 0 = 0
  one : toFun 1 = 1
  onto : Function.Surjective toFun

namespace BraidHeight

variable (h : BraidHeight)

theorem strictMono : StrictMono h.toFun :=
  strictMono_of_deriv_pos h.positive

theorem maps_unit {z : ℝ} (hz : z ∈ Icc 0 1) : h.toFun z ∈ Icc 0 1 := by
  simpa only [mem_Icc,h.zero,h.one] using And.intro (h.strictMono.monotone hz.1) (h.strictMono.monotone hz.2)

private def value (t z : ℝ) :=
  (1-Real.smoothTransition t)*z + Real.smoothTransition t * h.toFun z

private theorem smooth_value : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ h.value p.1 p.2) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (h.smooth.comp contDiff_snd))

private theorem hasDerivAt_value (t z : ℝ) :
    HasDerivAt (h.value t) (1-Real.smoothTransition t + Real.smoothTransition t*deriv h.toFun z) z := by
  unfold value
  simpa only [mul_one,Pi.add_def,id_eq] using ((hasDerivAt_id z).const_mul (1-Real.smoothTransition t)).add
    (((h.smooth.differentiable (by decide) z).hasDerivAt).const_mul (Real.smoothTransition t))

private theorem value_pos (t z : ℝ) : 0 < deriv (h.value t) z := by
  rw [(h.hasDerivAt_value t z).deriv]
  rcases (Real.smoothTransition.le_one t).lt_or_eq with lt|eq
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr lt)
      (mul_nonneg (Real.smoothTransition.nonneg _) (h.positive _).le)
  · simp [eq,h.positive]

private theorem bijective_value (t : ℝ) : Function.Bijective (h.value t) := by
  refine ⟨(strictMono_of_deriv_pos (h.value_pos t)).injective,?_⟩
  intro y
  obtain ⟨z,hz⟩ := h.onto y
  let l := min z y
  let u := max z y
  have low : h.value t l ≤ y := by
    have le₁ := mul_le_mul_of_nonneg_left (min_le_right z y)
      (sub_nonneg.mpr (Real.smoothTransition.le_one t))
    have le₂ := mul_le_mul_of_nonneg_left ((h.strictMono.monotone (min_le_left z y)).trans_eq hz)
      (Real.smoothTransition.nonneg t)
    change (1-_)*min z y + _*_ ≤ y
    linarith only [le₁,le₂]
  have high : y ≤ h.value t u := by
    have le₁ := mul_le_mul_of_nonneg_left (le_max_right z y)
      (sub_nonneg.mpr (Real.smoothTransition.le_one t))
    have le₂ := mul_le_mul_of_nonneg_left (hz ▸ h.strictMono.monotone (le_max_left z y))
      (Real.smoothTransition.nonneg t)
    change y ≤ (1-_)*max z y + _*_
    linarith only [le₁,le₂]
  have cont : Continuous (h.value t) := (h.smooth_value.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (min_le_max) cont.continuousOn ⟨low,high⟩
  exact ⟨x,hx⟩

private def motion (p : ℝ × ℝ) := (p.1,h.value p.1 p.2)

private theorem motion_smooth : ContDiff ℝ ∞ h.motion := contDiff_fst.prodMk h.smooth_value

private theorem motion_bijective : Function.Bijective h.motion := by
  constructor
  · rintro ⟨t,z⟩ ⟨u,w⟩ eq
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    exact Prod.ext rfl ((h.bijective_value _).1 he)
  · rintro ⟨t,z⟩
    obtain ⟨w,hw⟩ := (h.bijective_value t).2 z
    exact ⟨(t,w),Prod.ext rfl hw⟩

private def equiv := Equiv.ofBijective h.motion h.motion_bijective

private theorem smooth_inverse : ContDiff ℝ ∞ (h.equiv.symm : ℝ × ℝ → ℝ × ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨p,rfl⟩ := h.motion_bijective.2 y
  let L := fderiv ℝ h.motion p
  have hd : HasFDerivAt h.motion L p := (h.motion_smooth.differentiable (by decide) p).hasFDerivAt
  have fst (v) : (L v).1 = v.1 := congrArg (fun m : (ℝ × ℝ) →L[ℝ] ℝ ↦ m v)
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hd).unique
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt)
  have snd (z : ℝ) : (L (0,z)).2 = z*deriv (h.value p.1) p.2 := by
    have incl : HasFDerivAt (fun x : ℝ ↦ (p.1,x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have dh := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hd).comp (f := fun x : ℝ ↦ (p.1,x)) p.2 incl
    have eq := dh.unique (h.hasDerivAt_value p.1 p.2).hasFDerivAt
    simpa [ContinuousLinearMap.comp_apply,(h.hasDerivAt_value p.1 p.2).deriv] using
      congrArg (fun m : ℝ →L[ℝ] ℝ ↦ m z) eq
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    rintro ⟨t,z⟩ zero
    have e : t = 0 := (fst (t,z)).symm.trans (congrArg Prod.fst zero)
    subst t
    have e := (snd z).symm.trans (congrArg Prod.snd zero)
    exact Prod.ext rfl ((mul_eq_zero.mp e).resolve_right (h.value_pos ..).ne')))
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have hA : HasFDerivAt h.motion (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := hd
  let localMap := h.motion_smooth.contDiffAt.toOpenPartialHomeomorph h.motion hA (by decide)
  have src : p ∈ localMap.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hA _
  have eq : (h.equiv.symm : ℝ × ℝ → ℝ × ℝ) =ᶠ[𝓝 (h.motion p)] localMap.symm := by
    filter_upwards [localMap.open_target.mem_nhds (localMap.map_source src)] with y hy
    apply h.motion_bijective.1
    exact (h.equiv.apply_symm_apply y).trans (localMap.right_inv hy).symm
  exact (h.motion_smooth.contDiffAt.to_localInverse hA (by decide)).congr_of_eventuallyEq eq

private theorem value_zero (t : ℝ) : h.value t 0 = 0 := by simp [value,h.zero]
private theorem value_one (t : ℝ) : h.value t 1 = 1 := by simp [value,h.one]
private theorem inverse_time (t z : ℝ) : (h.equiv.symm (t,z)).1 = t :=
  congrArg Prod.fst (h.equiv.apply_symm_apply (t,z))

/-- Change only height using a smooth family of diffeomorphisms relative to the slab faces. -/
private def isotopy : AmbientIsotopy where
  forward p := (p.2.1,p.2.2.1,h.value p.1 p.2.2.2)
  backward p := (p.2.1,p.2.2.1,(h.equiv.symm (p.1,p.2.2.2)).2)
  smooth := contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (h.smooth_value.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)))
  smooth_inv := contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (h.smooth_inverse.snd.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)))
  maps_slab t _ p hp := by
    have mono := (strictMono_of_deriv_pos (h.value_pos t)).monotone
    exact ⟨(h.value_zero t).symm.le.trans (mono hp.1),(mono hp.2).trans (h.value_one t).le⟩
  inv_maps_slab t _ p hp := by
    have mono := strictMono_of_deriv_pos (h.value_pos t)
    have he := congrArg Prod.snd (h.equiv.apply_symm_apply (t,p.2.2))
    change h.value (h.equiv.symm (t,p.2.2)).1 _ = p.2.2 at he
    rw [h.inverse_time] at he
    exact ⟨mono.le_iff_le.mp ((h.value_zero t).le.trans (he ▸ hp.1)),
      mono.le_iff_le.mp ((he ▸ hp.2).trans (h.value_one t).symm.le)⟩
  left_inv t _ p _ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (h.equiv.symm (h.equiv (t,p.2.2))).2 = p.2.2
    rw [h.equiv.symm_apply_apply]
  right_inv t _ p _ := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have eq := congrArg (fun q : ℝ × ℝ ↦ q.2) (h.equiv.apply_symm_apply (t,p.2.2))
    change h.value (h.equiv.symm (t,p.2.2)).1 (h.equiv.symm (t,p.2.2)).2 = p.2.2 at eq
    rwa [h.inverse_time] at eq
  start p _ := Prod.ext rfl (Prod.ext rfl (by simp [value,Real.smoothTransition.zero]))
  fixed t _ p hp := Prod.ext rfl (Prod.ext rfl
    (hp.elim (fun he ↦ he ▸ h.value_zero t) (fun he ↦ he ▸ h.value_one t)))

/-- The spatial height change is the endpoint of a relative ambient isotopy. -/
theorem exists_isotopy : ∃ I : AmbientIsotopy, ∀ p : Space,
    I.endpoint p = (p.1,p.2.1,h.toFun p.2.2) :=
  ⟨h.isotopy,fun p ↦ Prod.ext rfl (Prod.ext rfl (by change h.value 1 _ = _; simp [value]))⟩

/-- Differential of the longitudinal change on the parameter square. -/
theorem hasFDerivAt_parameter (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1,h.toFun q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((deriv h.toFun p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
    (((h.smooth.differentiable (by decide) p.2).hasDerivAt.hasFDerivAt).comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  convert d using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext rfl (mul_comm _ _)

/-- Precompose the longitudinal parameter of a patch with an increasing change of height. -/
def patch (P : SmoothPatch) : SmoothPatch where
  param p := P.param (p.1,h.toFun p.2)
  smooth := P.smooth.comp (contDiff_fst.prodMk (h.smooth.comp contDiff_snd))
  immersion p hp := by
    have du := h.hasFDerivAt_parameter p
    have eq : fderiv ℝ (fun q : ℝ × ℝ ↦ P.param (q.1,h.toFun q.2)) p = _ :=
      ((P.smooth.differentiable (by decide) _).hasFDerivAt.comp p du).fderiv
    rw [eq]
    apply (P.immersion (p.1,h.toFun p.2) ⟨hp.1,h.maps_unit hp.2⟩).comp
    rintro ⟨u,z⟩ ⟨v,w⟩ eq
    change (u,deriv h.toFun p.2*z) = (v,deriv h.toFun p.2*w) at eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    exact Prod.ext rfl (mul_left_cancel₀ (h.positive _).ne' e)

theorem patch_orientedSupport (P : SmoothPatch) : (h.patch P).orientedSupport = P.orientedSupport := by
  have vol (p : ℝ × ℝ) (v : Space) :
      orientedVolume (fderiv ℝ (h.patch P).param p (1,0)) (fderiv ℝ (h.patch P).param p (0,1)) v =
        deriv h.toFun p.2 * orientedVolume (fderiv ℝ P.param (p.1,h.toFun p.2) (1,0))
          (fderiv ℝ P.param (p.1,h.toFun p.2) (0,1)) v := by
    let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((deriv h.toFun p.2) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have du : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1,h.toFun q.2)) L p := h.hasFDerivAt_parameter p
    have eq : fderiv ℝ (h.patch P).param p = _ :=
      ((P.smooth.differentiable (by decide) _).hasFDerivAt.comp p du).fderiv
    have l₁ : L (1,0) = (1,0) := Prod.ext rfl (mul_zero _)
    have l₂ : L (0,1) = deriv h.toFun p.2 • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [L]
    rw [eq]
    simp only [ContinuousLinearMap.comp_apply,l₁,l₂,map_smul,orientedVolume,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    ring
  ext x
  constructor
  · rintro ⟨p,hp,eq,hv⟩
    exact ⟨(p.1,h.toFun p.2),⟨hp.1,h.maps_unit hp.2⟩,eq,(mul_pos_iff_of_pos_left (h.positive _)).mp ((vol ..) ▸ hv)⟩
  · rintro ⟨⟨u,z⟩,hp,eq,hv⟩
    obtain ⟨w,rfl⟩ := h.onto z
    have hw : w ∈ Icc 0 1 := ⟨h.strictMono.le_iff_le.mp (h.zero.le.trans hp.2.1),
      h.strictMono.le_iff_le.mp (hp.2.2.trans h.one.symm.le)⟩
    exact ⟨(u,w),⟨hp.1,hw⟩,eq,(vol ..).symm ▸ mul_pos (h.positive _) hv⟩


/-- Run a height-preserving horizontal motion in the new time coordinate. -/
def reparamIsotopy (I : AmbientIsotopy) (hz : ∀ τ p, (I.forward (τ,p)).2.2 = p.2.2) : AmbientIsotopy where
  forward q :=
    let v := I.forward (q.1,q.2.1,q.2.2.1,h.toFun q.2.2.2)
    (v.1,v.2.1,q.2.2.2)
  backward q :=
    let v := I.backward (q.1,q.2.1,q.2.2.1,h.toFun q.2.2.2)
    (v.1,v.2.1,q.2.2.2)
  smooth := by have hs := I.smooth; have hh := h.smooth; fun_prop
  smooth_inv := by have hs := I.smooth_inv; have hh := h.smooth; fun_prop
  maps_slab _ _ _ hp := hp
  inv_maps_slab _ _ _ hp := hp
  start p hp := by
    simp only [I.start (p.1,p.2.1,h.toFun p.2.2) (h.maps_unit hp)]
  fixed t ht p hp := by
    have hv : h.toFun p.2.2 = 0 ∨ h.toFun p.2.2 = 1 :=
      hp.imp (fun e ↦ (congrArg _ e).trans h.zero) (fun e ↦ (congrArg _ e).trans h.one)
    simp only [I.fixed t ht (p.1,p.2.1,h.toFun p.2.2) hv]
  left_inv t ht p hp := by
    let q : Space := (p.1,p.2.1,h.toFun p.2.2)
    have eq : ((I.forward (t,q)).1,(I.forward (t,q)).2.1,h.toFun p.2.2) = I.forward (t,q) :=
      Prod.ext rfl (Prod.ext rfl (hz t q).symm)
    change ((I.backward (t,_)).1,(I.backward (t,_)).2.1,p.2.2) = p
    rw [eq,I.left_inv t ht q (h.maps_unit hp)]
  right_inv t ht p hp := by
    let q : Space := (p.1,p.2.1,h.toFun p.2.2)
    have inv := I.right_inv t ht q (h.maps_unit hp)
    have height := hz t (I.backward (t,q))
    rw [inv] at height
    have eq : ((I.backward (t,q)).1,(I.backward (t,q)).2.1,h.toFun p.2.2) = I.backward (t,q) :=
      Prod.ext rfl (Prod.ext rfl height)
    change ((I.forward (t,_)).1,(I.forward (t,_)).2.1,p.2.2) = p
    rw [eq,inv]

theorem reparamIsotopy_collared (I : AmbientIsotopy) (hz) (hc : I.Collared) :
    (h.reparamIsotopy I hz).Collared := by
  obtain ⟨δ,hδ,fix⟩ := hc
  obtain ⟨a,ha⟩ := h.onto δ
  obtain ⟨b,hb⟩ := h.onto (1-δ)
  have a₀ := h.strictMono.lt_iff_lt.mp (show h.toFun 0 < h.toFun a by rw [h.zero,ha]; exact hδ)
  have b₁ := h.strictMono.lt_iff_lt.mp (show h.toFun b < h.toFun 1 by rw [h.one,hb]; linarith)
  refine ⟨min a (1-b),lt_min a₀ (sub_pos.mpr b₁),?_⟩
  intro p hp
  have side : h.toFun p.2.2 < δ ∨ 1-δ < h.toFun p.2.2 := by
    rcases hp with lo|hi
    · exact .inl ((h.strictMono (lo.trans_le (min_le_left ..))).trans_eq ha)
    · exact .inr (hb.symm.trans_lt (h.strictMono (by linarith only [hi,min_le_right a (1-b)])))
  let q : Space := (p.1,p.2.1,h.toFun p.2.2)
  change ((I.endpoint q).1,(I.endpoint q).2.1,p.2.2) = p
  rw [fix q side]


end BraidHeight

namespace BraidStrips

variable {n : ℕ} (B : BraidStrips n) (h : BraidHeight)

/-- Run the same braid with the new longitudinal parameter. -/
def reparam : BraidStrips n where
  horizontal i := B.horizontal i ∘ h.toFun
  depth i := B.depth i ∘ h.toFun
  smooth_horizontal i := (B.smooth_horizontal i).comp h.smooth
  smooth_depth i := (B.smooth_depth i).comp h.smooth
  perm := B.perm
  separated i j ne z hz := B.separated i j ne _ (h.maps_unit hz)
  collars := by
    obtain ⟨δ,hδ,hd,lo,hi⟩ := B.collars
    obtain ⟨a,ha⟩ := h.onto δ
    obtain ⟨b,hb⟩ := h.onto (1-δ)
    have a₀ := h.strictMono.lt_iff_lt.mp (show h.toFun 0 < h.toFun a by rw [ha,h.zero]; exact hδ)
    have b₁ := h.strictMono.lt_iff_lt.mp (show h.toFun b < h.toFun 1 by rw [hb,h.one]; linarith)
    refine ⟨min (1/4) (min a (1-b)),lt_min (by norm_num) (lt_min a₀ (sub_pos.mpr b₁)),
      (min_le_left ..).trans_lt (by norm_num),?_,?_⟩
    · intro i z hz
      apply lo
      exact ⟨h.zero ▸ h.strictMono.monotone hz.1,ha ▸ h.strictMono.monotone
        (hz.2.trans ((min_le_right ..).trans (min_le_left ..)))⟩
    · intro i z hz
      apply hi
      have le : min (1/4:ℝ) (min a (1-b)) ≤ 1-b := (min_le_right ..).trans (min_le_right ..)
      exact ⟨hb ▸ h.strictMono.monotone (by linarith [hz.1]),h.one ▸ h.strictMono.monotone hz.2⟩

end BraidStrips

end

end Turaev94.RibbonGraphs
