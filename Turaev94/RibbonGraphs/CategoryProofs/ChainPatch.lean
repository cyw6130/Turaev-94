/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainParam
public import Turaev94.RibbonGraphs.Composition

/-!
# Smooth patches assembled from a finite chain

Rescaling the longitudinal coordinate puts finitely many unit strips in the
parameter square. On each closed strip, including both endpoints, the derivative
is that of the original chart with its longitudinal tangent multiplied by the
number of pieces. This preserves the full oriented support.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StripChain

open Set Filter
open scoped Topology ContDiff

noncomputable section

/-- One chart for a chain of `n` pieces with a unit longitudinal parameter. -/
def unitParam (n : ℕ) (F : ℤ → ℝ × ℝ → Space) (p : ℝ × ℝ) : Space :=
  param F (p.1,n*p.2)

private def stretch (n : ℕ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((n : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem stretch_apply (n : ℕ) (p : ℝ × ℝ) : stretch n p = (p.1,n*p.2) := rfl

/-- Every point of a finite chain lies in one of its closed constituent strips,
including the point at the very end of the chain. -/
theorem exists_strip {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ j : Fin n, (n : ℝ)*t - j.val ∈ Icc (0:ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases ht.2.lt_or_eq with h|rfl
  · let z := (n : ℝ)*t
    have hz : 0 ≤ z := mul_nonneg hn'.le ht.1
    have hz' : z < n := by dsimp [z]; nlinarith
    have hj : ⌊z⌋₊ < n := (Nat.floor_lt hz).mpr hz'
    exact ⟨⟨_,hj⟩,sub_nonneg.mpr (Nat.floor_le hz),
      sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one z).le⟩
  · refine ⟨⟨n-1,by omega⟩,?_⟩
    simp [Nat.cast_sub (by omega : 1 ≤ n)]

variable {F : ℤ → ℝ × ℝ → Space} (h : Compatible F)

include h in
private theorem unitParam_eventuallyEq {n : ℕ} (j : Fin n) (p : ℝ × ℝ)
    (hj : (n : ℝ)*p.2-j.val ∈ Icc (0:ℝ) 1) :
    unitParam n F =ᶠ[𝓝 p] fun q ↦ F j.val (q.1,n*q.2-j.val) := by
  have hs : (stretch n p).2 ∈ Icc ((j.val : ℤ) : ℝ) ((j.val : ℤ)+1) := by
    rw [stretch_apply]
    simp only [Int.cast_natCast,mem_Icc] at *
    constructor <;> linarith [hj.1,hj.2]
  exact (param_eventuallyEq_chartAt h hs).comp_tendsto (stretch n).continuous.continuousAt

include h in
theorem unitParam_apply {n : ℕ} (j : Fin n) (p : ℝ × ℝ)
    (hj : (n : ℝ)*p.2-j.val ∈ Icc (0:ℝ) 1) :
    unitParam n F p = F j.val (p.1,n*p.2-j.val) :=
  (unitParam_eventuallyEq h j p hj).eq_of_nhds

variable (hs : ∀ j, ContDiff ℝ ∞ (F j))

include h hs in
private theorem unitParam_fderiv {n : ℕ} (j : Fin n) (p : ℝ × ℝ)
    (hj : (n : ℝ)*p.2-j.val ∈ Icc (0:ℝ) 1) :
    fderiv ℝ (unitParam n F) p =
      (fderiv ℝ (F j.val) (p.1,n*p.2-j.val)).comp (stretch n) := by
  let φ (q : ℝ × ℝ) := (q.1,(n : ℝ)*q.2-j.val)
  have eq : φ = fun q ↦ stretch n q - (0,(j.val : ℝ)) := by
    funext q
    simp [φ,stretch_apply]
  have hd : HasFDerivAt φ (stretch n) p := eq ▸ (stretch n).hasFDerivAt.sub_const _
  rw [(unitParam_eventuallyEq h j p hj).fderiv_eq]
  exact (((hs _).differentiable (by decide) _).hasFDerivAt.comp p hd).fderiv

/-- Assemble a nonempty finite sequence of regular patches in compatible charts. The
integer-indexed family supplies smooth extensions past the two outer ends. -/
def patch {n : ℕ} (hn : 0 < n) (P : Fin n → SmoothPatch)
    (charts : ∀ j : Fin n, F j.val = (P j).param) : SmoothPatch where
  param := unitParam n F
  smooth := (contDiff_param hs h).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  immersion p hp := by
    obtain ⟨j,hj⟩ := exists_strip hn hp.2
    rw [unitParam_fderiv h hs j p hj, charts]
    apply Function.Injective.comp ((P j).immersion (p.1,(n:ℝ)*p.2-j.val) ⟨hp.1,hj⟩)
    intro x y he
    obtain ⟨hw,ht⟩ := Prod.mk.inj he
    exact Prod.ext hw ((mul_right_inj' (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)).mp ht)

variable {n : ℕ} (hn : 0 < n) (P : Fin n → SmoothPatch)
    (charts : ∀ j : Fin n, F j.val = (P j).param)

private theorem reindex {n : ℕ} (hn : 0 < n) (j : Fin n) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    ((j.val : ℝ)+z)/n ∈ Icc (0:ℝ) 1 ∧ (n : ℝ)*((j.val+z)/n)-j.val = z := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : (j.val : ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  exact ⟨⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hz.1) hpos.le,
    (div_le_iff₀ hpos).mpr (by linarith [hz.2])⟩,by field_simp; ring⟩

include h hs charts in
private theorem unitParam_orientedVolume (j : Fin n) (p : ℝ × ℝ)
    (hj : (n : ℝ)*p.2-j.val ∈ Icc (0:ℝ) 1) (v : Space) :
    let D := fderiv ℝ (P j).param (p.1,n*p.2-j.val)
    orientedVolume (fderiv ℝ (unitParam n F) p (1,0)) (fderiv ℝ (unitParam n F) p (0,1)) v =
      (n : ℝ)*orientedVolume (D (1,0)) (D (0,1)) v := by
  dsimp only
  rw [unitParam_fderiv h hs j p hj, charts]
  simp only [ContinuousLinearMap.comp_apply, stretch_apply, mul_zero, mul_one]
  rw [show ((0:ℝ),(n : ℝ)) = (n : ℝ) • (0,1) by simp, map_smul]
  simp [orientedVolume]
  ring

/-- Full positive transverse half-spaces are preserved at the seams as well as
in the interiors of the constituent strips. -/
theorem patch_orientedSupport :
    (patch h hs hn P charts).orientedSupport = ⋃ j, (P j).orientedSupport := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  ext ⟨x,v⟩
  constructor
  · rintro ⟨p,hp,rfl,hv⟩
    obtain ⟨j,hj⟩ := exists_strip hn hp.2
    change 0 < orientedVolume (fderiv ℝ (unitParam n F) p (1,0))
      (fderiv ℝ (unitParam n F) p (0,1)) v at hv
    rw [unitParam_orientedVolume h hs P charts j p hj] at hv
    refine mem_iUnion.mpr ⟨j,(p.1,n*p.2-j.val),⟨hp.1,hj⟩,?_,(mul_pos_iff_of_pos_left hpos).mp hv⟩
    exact ((unitParam_apply h j p hj).trans (congrFun (charts j) _)).symm
  · intro hv
    obtain ⟨j,q,hq,he,hv⟩ := mem_iUnion.mp hv
    let p : ℝ × ℝ := (q.1,(j.val+q.2)/n)
    obtain ⟨hp,eq⟩ := reindex hn j hq.2
    have hj : (n : ℝ)*p.2-j.val ∈ Icc (0:ℝ) 1 := eq ▸ hq.2
    refine ⟨p,⟨hq.1,hp⟩,?_,?_⟩
    · change unitParam n F p = x
      rw [unitParam_apply h j p hj, charts]
      simpa only [p,eq] using he
    · change 0 < orientedVolume (fderiv ℝ (unitParam n F) p (1,0))
        (fderiv ℝ (unitParam n F) p (0,1)) v
      rw [unitParam_orientedVolume h hs P charts j p hj]
      simpa only [p,eq] using mul_pos hpos hv

/-- The assembled patch has precisely the union of the constituent images. -/
theorem patch_support :
    (patch h hs hn P charts).support = ⋃ j, (P j).support := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨j,hj⟩ := exists_strip hn hp.2
    exact mem_iUnion.mpr ⟨j,(p.1,n*p.2-j.val),⟨hp.1,hj⟩,((unitParam_apply h j p hj).trans (congrFun (charts j) _)).symm⟩
  · intro hx
    obtain ⟨j,p,hp,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨ht,eq⟩ := reindex hn j hp.2
    refine ⟨(p.1,((j.val:ℝ)+p.2)/n),⟨hp.1,ht⟩,?_⟩
    change unitParam n F _ = _
    have hj : (n:ℝ)*((j.val+p.2)/n)-j.val ∈ Icc 0 1 := by rw [eq]; exact hp.2
    rw [unitParam_apply h j _ hj,charts]
    simp only [eq]

include hn h charts in
/-- A side with fixed transverse coordinate follows the corresponding sides of
all pieces in their order along the chain. -/
theorem unitParam_side (x : ℝ) :
    (fun t ↦ unitParam n F (x,t)) '' Icc 0 1 =
      ⋃ j : Fin n, (fun t ↦ (P j).param (x,t)) '' Icc 0 1 := by
  ext w
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨j,hj⟩ := exists_strip hn ht
    exact mem_iUnion.mpr ⟨j,_,hj,((unitParam_apply h j (x,t) hj).trans (congrFun (charts j) _)).symm⟩
  · intro hw
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hw
    obtain ⟨ht,eq⟩ := reindex hn j hz
    refine ⟨_,ht,?_⟩
    change unitParam n F (x,(j.val+z)/n) = (P j).param (x,z)
    have hj : (n:ℝ)*((j.val+z)/n)-j.val ∈ Icc 0 1 := by rw [eq]; exact hz
    rw [unitParam_apply h j (x,(j.val+z)/n) hj, charts]
    simp only [eq]

end

end Turaev94.RibbonGraphs.StripChain
