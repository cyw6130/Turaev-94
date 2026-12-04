/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainReparam
public import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Restricting a strand between two transverse cuts

The longitudinal endpoints of an arc may vary with the transverse material
coordinate. Positive interpolation gives an embedded rectangular piece. On an
annulus the calculation uses real angular lifts, so a piece may cross the
periodic seam. Reversing the transverse coordinate in its new rectangle
preserves the surface orientation and selects the original directed boundary.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function
open scoped ContDiff

noncomputable section

/-- Two ordered graphs in the material coordinates of a strand. -/
structure StrandWindow where
  lower : ℝ → ℝ
  upper : ℝ → ℝ
  smooth_lower : ContDiff ℝ ∞ lower
  smooth_upper : ContDiff ℝ ∞ upper
  ordered : ∀ u ∈ Icc (0:ℝ) 1, lower u < upper u

namespace StrandWindow

variable (W : StrandWindow)

/-- The material interval in a fiber, interpolated from bottom to top. -/
def parameter (p : ℝ × ℝ) := W.lower p.1 + p.2 * (W.upper p.1 - W.lower p.1)

theorem smooth_parameter : ContDiff ℝ ∞ W.parameter :=
  (W.smooth_lower.comp contDiff_fst).add (contDiff_snd.mul
    ((W.smooth_upper.comp contDiff_fst).sub (W.smooth_lower.comp contDiff_fst)))

theorem range_parameter (u : ℝ) (hu : u ∈ Icc 0 1) :
    (fun t ↦ W.parameter (u,t)) '' Icc 0 1 = Icc (W.lower u) (W.upper u) := by
  have pos := sub_pos.mpr (W.ordered u hu)
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨by dsimp [parameter]; nlinarith only [mul_nonneg hs.1 pos.le],
      by dsimp [parameter]; nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) pos.le]⟩
  · intro ht
    refine ⟨(t-W.lower u)/(W.upper u-W.lower u),⟨div_nonneg (sub_nonneg.mpr ht.1) pos.le,
      (div_le_one pos).mpr (sub_le_sub_right ht.2 _)⟩,?_⟩
    simp [parameter, pos.ne']

/-- A positively oriented parametrization of the material region in a band. -/
def bandMap (p : ℝ × ℝ) := (p.1,W.parameter p)

theorem bandMap_det (p : ℝ × ℝ) : stripDet (fderiv ℝ W.bandMap p) = W.upper p.1-W.lower p.1 := by
  let a := (W.smooth_lower.differentiable (by decide) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  let b := (W.smooth_upper.differentiable (by decide) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have deriv := hasFDerivAt_fst.prodMk (a.add (hasFDerivAt_snd.mul (b.sub a)))
  rw [show fderiv ℝ W.bandMap p = _ from deriv.fderiv]
  simp [stripDet]

theorem injOn_bandMap : InjOn W.bandMap unitSquare := by
  rintro ⟨u,v⟩ hp ⟨x,t⟩ hq eq
  obtain ⟨rfl,ht⟩ := Prod.mk.inj eq
  exact Prod.ext rfl (mul_right_cancel₀ (sub_pos.mpr (W.ordered u hp.1)).ne' (add_left_cancel ht))

theorem mem_window {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    W.parameter (u,v) ∈ Icc (W.lower u) (W.upper u) :=
  W.range_parameter u hu ▸ mem_image_of_mem _ hv

/-- The band between the two cut arcs of a band. -/
def band (B : Band) (inside : ∀ u ∈ Icc (0:ℝ) 1, Icc (W.lower u) (W.upper u) ⊆ Icc 0 1) : Band where
  param := B.param ∘ W.bandMap
  smooth := B.smooth.comp (contDiff_fst.prodMk W.smooth_parameter)
  immersion p hp := by
    rw [fderiv_comp (f := W.bandMap) p (B.smooth.differentiable (by decide) _)
      ((contDiff_fst.prodMk W.smooth_parameter).differentiable (by decide) p)]
    exact (B.immersion (W.bandMap p) ⟨hp.1,inside _ hp.1 (W.mem_window hp.1 hp.2)⟩).comp
      (injective_of_stripDet_pos ((W.bandMap_det p).symm ▸ sub_pos.mpr (W.ordered _ hp.1)))
  embedding := B.embedding.comp W.injOn_bandMap
    fun p hp ↦ ⟨hp.1,inside _ hp.1 (W.mem_window hp.1 hp.2)⟩
  start := B.start

private theorem normal_halfspace (P : SmoothPatch) {φ : ℝ × ℝ → ℝ × ℝ} (sm : ContDiff ℝ ∞ φ)
    (p : ℝ × ℝ) (pos : 0 < stripDet (fderiv ℝ φ p)) (v : Space) :
    let A := fderiv ℝ (P.param ∘ φ) p
    let B := fderiv ℝ P.param (φ p)
    0 < orientedVolume (A (1,0)) (A (0,1)) v ↔ 0 < orientedVolume (B (1,0)) (B (0,1)) v := by
  dsimp only
  rw [fderiv_comp p (P.smooth.differentiable (by decide) _) (sm.differentiable (by decide) _)]
  exact (orientedVolume_comp_strip _ _ v).symm ▸ mul_pos_iff_of_pos_left pos

/-- The cut band retains the transverse orientation on exactly its material region. -/
theorem band_orientedSupport (B : Band) (inside) :
    (W.band B inside).orientedSupport = {q | ∃ u ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (W.lower u) (W.upper u),
      B.param (u,t) = q.1 ∧ 0 < orientedVolume (fderiv ℝ B.param (u,t) (1,0))
        (fderiv ℝ B.param (u,t) (0,1)) q.2} := by
  have vol (p : ℝ × ℝ) (hp : p ∈ unitSquare) := normal_halfspace B.toSmoothPatch
    (φ := W.bandMap) (contDiff_fst.prodMk W.smooth_parameter) p
    ((W.bandMap_det p).symm ▸ sub_pos.mpr (W.ordered _ hp.1))
  ext ⟨q,v⟩
  constructor
  · rintro ⟨⟨u,t⟩,hp,eq,pos⟩
    exact ⟨u,hp.1,_,W.mem_window hp.1 hp.2,eq,(vol _ hp v).mp pos⟩
  · rintro ⟨u,hu,t,ht,eq,pos⟩
    obtain ⟨x,hx,rfl⟩ := (W.range_parameter u hu).symm ▸ ht
    exact ⟨(u,x),⟨hu,hx⟩,eq,(vol _ ⟨hu,hx⟩ v).mpr pos⟩

def turn (p : ℝ × ℝ) := (1-p.1,p.2)

theorem turn_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : turn p ∈ unitSquare :=
  ⟨⟨sub_nonneg.mpr hp.1.2,sub_le_self _ hp.1.1⟩,hp.2⟩

/-- Angular and radial coordinates on the annular piece. -/
def annulusMap (p : ℝ × ℝ) := ((W.bandMap (turn p)).2,(turn p).1)

theorem annulusMap_det (p : ℝ × ℝ) :
    stripDet (fderiv ℝ W.annulusMap p) = W.upper (1-p.1) - W.lower (1-p.1) := by
  let u := (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  let a := (W.smooth_lower.differentiable (by decide) (1-p.1)).hasFDerivAt.comp p u
  let b := (W.smooth_upper.differentiable (by decide) (1-p.1)).hasFDerivAt.comp p u
  have deriv := (a.add (hasFDerivAt_snd.mul (b.sub a))).prodMk u
  rw [show fderiv ℝ W.annulusMap p = _ from deriv.fderiv]
  simp [stripDet]

theorem smooth_annulusMap : ContDiff ℝ ∞ W.annulusMap :=
  (W.smooth_parameter.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).prodMk
    (contDiff_const.sub contDiff_fst)

private theorem annulus_derivative_mod (A : Annulus) (x u : ℝ) (hu : u ∈ Icc 0 1) :
    fderiv ℝ A.param (toIcoMod zero_lt_one 0 x,u) = fderiv ℝ A.param (x,u) := by
  let n := toIcoDiv (zero_lt_one' ℝ) 0 x
  let shift (p : ℝ × ℝ) := p - ((n:ℝ),0)
  have hs : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x,u) :=
    (hasFDerivAt_id _).sub_const _
  have h : EqOn (A.param ∘ shift) A.param (univ ×ˢ Icc 0 1) := by
    rintro ⟨a,b⟩ hb
    change A.param (a-(n:ℝ),b-0) = A.param (a,b)
    simpa only [sub_zero,zsmul_eq_mul,mul_one] using
      (A.periodic b hb.2).sub_zsmul_eq (x := a) n
  have atPoint : (x,u) ∈ univ ×ˢ Icc 0 1 := ⟨trivial,hu⟩
  have ud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0:ℝ) 1) := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have uniq := ud _ atPoint
  have hd := fderivWithin_congr' (𝕜 := ℝ) h atPoint
  rw [fderivWithin_eq_fderiv uniq ((A.smooth.differentiable (by decide) _).comp _ hs.differentiableAt),
    fderivWithin_eq_fderiv uniq (A.smooth.differentiable (by decide) _),
    fderiv_comp _ (A.smooth.differentiable (by decide) _) hs.differentiableAt,hs.fderiv] at hd
  change (fderiv ℝ A.param (x - (n:ℝ),u-0)).comp (ContinuousLinearMap.id ℝ _) =
    fderiv ℝ A.param (x,u) at hd
  simpa [toIcoMod,n] using hd

private theorem annulus_rank (A : Annulus) (x u : ℝ) (hu : u ∈ Icc 0 1) :
    Injective (fderiv ℝ A.param (x,u)) := by
  rw [← annulus_derivative_mod A x u hu]
  exact A.immersion _ ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one _),hu⟩

/-- Opening an annular arc of less than one turn yields a directed embedded band,
including when its two angular endpoints lie on opposite sides of the seam. -/
def annulusBand (A : Annulus)
    (short : ∀ u ∈ Icc (0:ℝ) 1, W.upper u - W.lower u < 1) : Band where
  param := A.param ∘ W.annulusMap
  smooth := A.smooth.comp W.smooth_annulusMap
  immersion p hp := by
    rw [fderiv_comp p (A.smooth.differentiable (by decide) _) (W.smooth_annulusMap.differentiable (by decide) _)]
    exact (annulus_rank A _ _ (turn_mem hp).1).comp
      (injective_of_stripDet_pos ((W.annulusMap_det p).symm ▸ sub_pos.mpr (W.ordered _ (turn_mem hp).1)))
  embedding := by
    intro p hp q hq eq
    let norm (r : ℝ × ℝ) := (toIcoMod zero_lt_one 0 r.1,r.2)
    have reduced (r : ℝ × ℝ) (hr : r.2 ∈ Icc 0 1) : A.param (norm r) = A.param r :=
      (A.periodic r.2 hr).sub_zsmul_eq _
    have dom (r : ℝ × ℝ) (hr : r ∈ unitSquare) : norm (W.annulusMap r) ∈ Ico 0 1 ×ˢ Icc 0 1 :=
      ⟨toIcoMod_mem_Ico' zero_lt_one _,(turn_mem hr).1⟩
    have same := A.embedding (dom p hp) (dom q hq)
      ((reduced _ (turn_mem hp).1).trans (eq.trans (reduced _ (turn_mem hq).1).symm))
    obtain ⟨angles,widths⟩ := Prod.mk.inj same
    have width : p.1 = q.1 := sub_right_injective widths
    obtain ⟨x,t⟩ := p
    obtain ⟨y,s⟩ := q
    dsimp only at width
    subst y
    obtain ⟨n,hn⟩ := (toIcoMod_eq_toIcoMod zero_lt_one).mp angles
    let u := 1-x
    have hu : u ∈ Icc 0 1 := (turn_mem hp).1
    have h₁ := W.mem_window hu hp.2
    have h₂ := W.mem_window hu hq.2
    have diff : W.parameter (u,s) - W.parameter (u,t) = (n:ℝ) := by simpa [annulusMap,bandMap,turn,u] using hn
    have small := short u hu
    have low : (-1:ℝ) < n := by linarith only [diff,h₁.2,h₂.1,small]
    have high : (n:ℝ) < 1 := by linarith only [diff,h₁.1,h₂.2,small]
    have zero : n = 0 := by
      have lo : -1 < n := by exact_mod_cast low
      have hi : n < 1 := by exact_mod_cast high
      omega
    rw [zero,Int.cast_zero,sub_eq_zero] at diff
    exact Prod.ext rfl (mul_right_cancel₀ (sub_pos.mpr (W.ordered u hu)).ne' (add_left_cancel diff.symm))
  start := if A.increasing then .bottom else .top

/-- Positive transverse vectors on an opened annular arc, in lifted angular coordinates. -/
theorem annulusBand_orientedSupport (A : Annulus) (short) :
    (W.annulusBand A short).orientedSupport = {q | ∃ u ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (W.lower u) (W.upper u),
      A.param (t,u) = q.1 ∧ 0 < orientedVolume (fderiv ℝ A.param (t,u) (1,0))
        (fderiv ℝ A.param (t,u) (0,1)) q.2} := by
  have vol (p : ℝ × ℝ) (hp : p ∈ unitSquare) := normal_halfspace A.toSmoothPatch
    W.smooth_annulusMap p ((W.annulusMap_det p).symm ▸ sub_pos.mpr (W.ordered _ (turn_mem hp).1))
  ext ⟨q,v⟩
  constructor
  · rintro ⟨p,hp,eq,pos⟩
    exact ⟨_,(turn_mem hp).1,_,W.mem_window (turn_mem hp).1 hp.2,eq,(vol p hp v).mp pos⟩
  · rintro ⟨u,hu,t,ht,eq,pos⟩
    obtain ⟨x,hx,rfl⟩ := (W.range_parameter u hu).symm ▸ ht
    have dom : (1-u,x) ∈ unitSquare := turn_mem (p := (u,x)) ⟨hu,hx⟩
    refine ⟨_,dom,?_,(vol _ dom v).mpr ?_⟩
    · simpa [annulusBand,annulusMap,bandMap,turn] using eq
    · simpa [annulusMap,bandMap,turn] using pos

/-- The directed side of a cut annular piece traces the same radial boundary
as the original directed annulus. -/
theorem annulusBand_directedSide (A : Annulus) (short) :
    let u := (if A.increasing then Base.bottom else .top).coordinate
    (W.annulusBand A short).directedSide =
      (fun t ↦ A.param (t,u)) '' Icc (W.lower u) (W.upper u) := by
  intro u
  have hu : u ∈ Icc (0:ℝ) 1 := by cases eq : A.increasing <;> simp [u,eq,Base.coordinate]
  rw [← W.range_parameter u hu,image_image]
  apply image_congr
  intro z _
  cases eq : A.increasing <;> simp [annulusBand,annulusMap,turn,bandMap,u,eq,Base.coordinate]

/-- Cutting a band retains the original material side even when the cutting
parameters depend on width. -/
theorem band_directedSide (B : Band) (inside) :
    let u : ℝ := if B.start = .bottom then 1 else 0
    (W.band B inside).directedSide =
      (fun t ↦ B.param (u,t)) '' Icc (W.lower u) (W.upper u) := by
  intro u
  have hu : u ∈ Icc (0:ℝ) 1 := by dsimp only [u]; split <;> norm_num
  rw [← W.range_parameter u hu,image_image]
  rfl

/-- A partition of a band's material interval recovers both the oriented surface
and the directed side of the original band. -/
theorem iUnion_band_pieces {ι : Type*} (W : ι → StrandWindow) (B : Band)
    (inside : ∀ i u, u ∈ Icc (0:ℝ) 1 → Icc ((W i).lower u) ((W i).upper u) ⊆ Icc 0 1)
    (cover : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ i, t ∈ Icc ((W i).lower u) ((W i).upper u)) :
    (⋃ i, ((W i).band B (inside i)).orientedSupport) = B.orientedSupport ∧
      (⋃ i, ((W i).band B (inside i)).directedSide) = B.directedSide := by
  constructor
  · ext ⟨p,v⟩
    simp only [mem_iUnion,band_orientedSupport,mem_ofPred_eq]
    constructor
    · rintro ⟨i,u,hu,t,ht,eq,pos⟩
      exact ⟨(u,t),⟨hu,inside i u hu ht⟩,eq,pos⟩
    · rintro ⟨⟨u,t⟩,hp,eq,pos⟩
      obtain ⟨i,hi⟩ := cover u hp.1 t hp.2
      exact ⟨i,u,hp.1,t,hi,eq,pos⟩
  · let u : ℝ := if B.start = .bottom then 1 else 0
    have hu : u ∈ Icc (0:ℝ) 1 := by dsimp only [u]; split <;> norm_num
    ext p
    simp_rw [band_directedSide]
    simp only [mem_iUnion,Band.directedSide,mem_image]
    constructor
    · rintro ⟨i,t,ht,eq⟩
      exact ⟨t,inside i u hu ht,eq⟩
    · rintro ⟨t,ht,eq⟩
      obtain ⟨i,hi⟩ := cover u hu t ht
      exact ⟨i,t,hi,eq⟩

/-- A collection of opened arcs covering each angular fiber modulo one
recovers the annulus with its original orientation and direction. -/
theorem iUnion_annulus_pieces {ι : Type*} (W : ι → StrandWindow) (A : Annulus)
    (short : ∀ i u, u ∈ Icc (0:ℝ) 1 → (W i).upper u - (W i).lower u < 1)
    (cover : ∀ u ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∃ i,
      ∃ a ∈ Icc ((W i).lower u) ((W i).upper u), toIcoMod zero_lt_one 0 a = toIcoMod zero_lt_one 0 t) :
    (⋃ i, ((W i).annulusBand A (short i)).orientedSupport) = A.orientedSupport ∧
      (⋃ i, ((W i).annulusBand A (short i)).directedSide) = A.directedBoundary := by
  have normalized (u t : ℝ) (hu : u ∈ Icc 0 1) : A.param (toIcoMod zero_lt_one 0 t,u) = A.param (t,u) :=
    (A.periodic u hu).sub_zsmul_eq _
  constructor
  · ext ⟨p,v⟩
    simp only [mem_iUnion,annulusBand_orientedSupport,mem_ofPred_eq]
    constructor
    · rintro ⟨i,u,hu,t,ht,eq,pos⟩
      refine ⟨(toIcoMod zero_lt_one 0 t,u),⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one _),hu⟩,
        (normalized _ _ hu).trans eq,?_⟩
      rwa [annulus_derivative_mod A t u hu]
    · rintro ⟨⟨t,u⟩,hp,eq,pos⟩
      obtain ⟨i,a,ha,he⟩ := cover u hp.2 t hp.1
      refine ⟨i,u,hp.2,a,ha,?_,?_⟩
      · rw [← normalized u a hp.2,he,normalized u t hp.2]
        exact eq
      · rwa [← annulus_derivative_mod A a u hp.2,he,annulus_derivative_mod A t u hp.2]
  · let u := (if A.increasing then Base.bottom else .top).coordinate
    have hu : u ∈ Icc (0:ℝ) 1 := by cases eq : A.increasing <;> simp [u,eq,Base.coordinate]
    ext p
    simp only [mem_iUnion,annulusBand_directedSide,Annulus.directedBoundary,SmoothPatch.base,mem_image]
    constructor
    · rintro ⟨i,t,_,eq⟩
      exact ⟨_,Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one t),(normalized _ _ hu).trans eq⟩
    · rintro ⟨t,ht,eq⟩
      obtain ⟨i,a,ha,he⟩ := cover u hu t ht
      exact ⟨i,a,ha,(normalized u a hu).symm.trans ((congrArg (fun x ↦ A.param (x,u)) he).trans
        ((normalized u t hu).trans eq))⟩


end StrandWindow

end

end Turaev94.RibbonGraphs
