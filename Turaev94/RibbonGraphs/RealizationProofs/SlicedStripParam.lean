/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedCoreParam
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackSurface

/-!
# The parameter of an original band inside a joined core

On strip number `j` of a chain of length `n`, the local directed coordinate
is `n * t - j`. Translation by one period permits the last endpoint of a
closed chain to be represented by the first angular parameter.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection
open scoped ContDiff Topology

noncomputable section

/-- The original longitudinal coordinate along a directed normalized strip. -/
def IntervalReparam.directedTime (τ : IntervalReparam) (a : Base) (z : ℝ) :=
  τ.toFun (1/2,a.atDistance z)

theorem IntervalReparam.bijOn_directedTime (τ : IntervalReparam) (a : Base) :
    BijOn (τ.directedTime a) (Icc (0:ℝ) 1) (Icc 0 1) := by
  apply (τ.bijective (1/2) (by norm_num)).comp
  exact ⟨a.mapsTo_atDistance,a.atDistance_involutive.injective.injOn,
    fun z hz ↦ ⟨_,a.mapsTo_atDistance hz,a.atDistance_involutive _⟩⟩

theorem IntervalReparam.interior_of_directedTime (τ : IntervalReparam) (a : Base) {z : ℝ}
    (hz : z ∈ Icc (0:ℝ) 1) (ht : τ.directedTime a z ∈ Ioo (0:ℝ) 1) : z ∈ Ioo (0:ℝ) 1 := by
  have h₀ := τ.at_zero (1/2) (by norm_num)
  have h₁ := τ.at_one (1/2) (by norm_num)
  constructor
  · apply hz.1.lt_of_ne
    rintro rfl
    cases a <;> norm_num [directedTime,Base.atDistance,Base.coordinate,Base.inwardSign,h₀,h₁] at ht
  · apply hz.2.lt_of_ne
    rintro rfl
    cases a <;> norm_num [directedTime,Base.atDistance,Base.coordinate,Base.inwardSign,h₀,h₁] at ht

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t a b : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {K : ColoredRibbonSurface C a b}

private theorem band_direction (B : Band) :
    B.start.inwardSign = (if B.start = .bottom then (1:ℝ) else -1) := by
  cases B.start <;> rfl

/-- A germ of the assembled chart and the strip's spatial and height formulas
give the local comparison with its original band. -/
theorem Band.TracksCompressedCore.exists_compression {D : Band} {i : Fin G.surface.bands}
    {off m : ℝ} {e : Base} {τ : IntervalReparam}
    (h : D.TracksCompressedCore (G.surface.band i) off e m τ) {q : K.surface.CorePoint}
    {N : ℕ} (hn : 0 < N) {j : Fin N} {shift : ℝ}
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (at_z : (N:ℝ)*(q.2.val+shift)-j.val = z)
    (germ : K.surface.coreCurve q.1 =ᶠ[𝓝 q.2.val]
      fun u ↦ D.param (1/2,(N:ℝ)*(u+shift)-j.val))
    (dir : K.surface.direction q.1 = 1)
    (col : StandardProjection.strandColor K q.1 = G.bandColor i)
    (inter : z ∈ Ioo (0:ℝ) 1 → K.surface.InteriorParameter q) :
    let B := G.surface.band i
    let p : G.surface.CorePoint := ⟨.inl i,τ.directedTime B.start z,(τ.bijOn_directedTime B.start).mapsTo hz⟩
    Nonempty (CoreCompression G K e off m p q) := by
  let B := G.surface.band i
  let u (x : ℝ) := (N:ℝ)*(x+shift)-j.val
  let f := τ.directedTime B.start ∘ u
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have du (x : ℝ) : HasDerivAt u (N:ℝ) x := by
    simpa [u] using (((hasDerivAt_id x).add_const shift).const_mul (N:ℝ)).sub_const (j.val:ℝ)
  have da (x : ℝ) : HasDerivAt B.start.atDistance B.start.inwardSign x := by
    change HasDerivAt (fun z ↦ B.start.coordinate + z * B.start.inwardSign) _ x
    simpa only [one_mul,id_eq] using
      (((hasDerivAt_id x).mul_const B.start.inwardSign).const_add B.start.coordinate)
  have dτ : Differentiable ℝ (fun v : ℝ ↦ τ.toFun (1/2,v)) :=
    (τ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  have df := (dτ (B.start.atDistance (u q.2.val))).hasDerivAt.comp q.2.val
    ((da (u q.2.val)).comp q.2.val (du _))
  have speed := τ.positive (1/2) (by norm_num) _ (B.start.mapsTo_atDistance hz)
  let l := (j.val:ℝ)/N - shift
  let r := ((j.val:ℝ)+1)/N - shift
  have mem (x : ℝ) : x ∈ Icc l r ↔ u x ∈ Icc (0:ℝ) 1 := by
    change (l ≤ x ∧ x ≤ r) ↔ 0 ≤ (N:ℝ)*(x+shift)-j.val ∧ (N:ℝ)*(x+shift)-j.val ≤ 1
    dsimp only [l,r]
    rw [sub_le_iff_le_add,le_sub_iff_add_le,div_le_iff₀ hN,le_div_iff₀ hN]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> nlinarith
  have atq : u q.2.val = z := at_z
  have hmem := (mem q.2.val).mpr (atq ▸ hz)
  let p : G.surface.CorePoint := ⟨.inl i,τ.directedTime B.start z,(τ.bijOn_directedTime B.start).mapsTo hz⟩
  have ht : f q.2.val = p.2.val := congrArg (τ.directedTime B.start) atq
  have hs : ContDiff ℝ ∞ f := by
    apply τ.smooth.comp
    apply ContDiff.prodMk contDiff_const
    change ContDiff ℝ ∞ (fun x : ℝ ↦ B.start.coordinate + ((N:ℝ)*(x+shift)-j.val)*B.start.inwardSign)
    fun_prop
  change Nonempty (CoreCompression G K e off m p q)
  refine ⟨⟨f,hs,ht,?_,col,fun hi ↦ inter (τ.interior_of_directedTime B.start hz hi),l,r,
    sub_lt_sub_right ((div_lt_div_iff_of_pos_right hN).mpr (by linarith)) _,hmem,?_,?_⟩⟩
  · rw [dir,one_mul]
    change 0 < deriv f q.2.val * (if B.start = .bottom then 1 else -1)
    rw [← band_direction B,show deriv f q.2.val = _ from df.deriv,atq]
    cases ha : B.start <;> simp only [ha,Base.inwardSign] at speed ⊢ <;> nlinarith [mul_pos speed hN]
  · filter_upwards [germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hm
    change (K.surface.coreCurve q.1 x).2.2 = _
    rw [hx]
    exact (h (u x) ((mem x).mp hm)).1
  · intro far
    have hc : Continuous (fun x ↦ e.atDistance (G.surface.heightFunction p.1 (f x))) := by
      dsimp [Base.atDistance]
      exact continuous_const.add (((G.surface.smooth_projectedCore p.1).snd.continuous.comp hs.continuous).mul continuous_const)
    have far' : m < e.atDistance (G.surface.heightFunction p.1 (f q.2.val)) := by rw [ht]; exact far
    have near := hc.continuousAt (x := q.2.val) |>.eventually_const_lt far'
    filter_upwards [germ.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      near.filter_mono nhdsWithin_le_nhds] with x hx hm hf
    exact hx.trans ((h (u x) ((mem x).mp hm)).2 hf.le)

end

end Turaev94.RibbonGraphs
