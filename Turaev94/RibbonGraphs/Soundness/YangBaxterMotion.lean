/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.DepthTranslation
public import Turaev94.RibbonGraphs.RealizationProofs.PlacementIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Shears on the three bands at a resolved triple point

A depth translation can prescribe independent displacements on disjoint compact
parts of the picture. Once the bands reach distinct depths, a horizontal shear
can move each full interval to its new abscissa. Both motions fix the boundary
planes, including the points outside the ribbons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BraidStrips

open Set CategoryTheory LateralPlacement
open scoped ContDiff

noncomputable section

/-- Smooth weights separating finitely many disjoint compact plane sets. -/
private theorem exists_weights {n : ℕ} (S : Fin n → Set (ℝ × ℝ))
    (closed : ∀ i, IsClosed (S i)) (sep : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    ∃ w : Fin n → ℝ × ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (w i)) ∧
      ∀ i j p, p ∈ S j → w i p = if j = i then 1 else 0 := by
  classical
  let T (i : Fin n) := ⋃ j : {j : Fin n // j ≠ i}, S j
  have disj (i) : Disjoint (T i) (S i) := disjoint_iUnion_left.mpr fun j ↦ sep j.property
  choose w hw _ hz ho using fun i ↦ exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (isClosed_iUnion_of_finite fun j : {j : Fin n // j ≠ i} ↦ closed j) (closed i) (disj i)
  refine ⟨w, hw, ?_⟩
  intro i j p hp
  split
  · next e => exact (ho i p).mp (e ▸ hp)
  · next e => exact (hz i p).mp (mem_iUnion.mpr ⟨⟨j,e⟩,hp⟩)

/-- Add a common height profile, multiplied by the strand label, to the depth
of each band. Only the portions where this profile is active need separation in projection. -/
theorem exists_depth_translation {n : ℕ} (x : Fin n → ℝ → ℝ) (hx : ∀ i, Continuous (x i))
    (label : Fin n → ℝ) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (collar : ∃ δ : ℝ, 0 < δ ∧ ∀ z, z < δ ∨ 1-δ < z → b z = 0)
    {A : Set ℝ} (hA : IsCompact A) (off : ∀ z ∈ Icc 0 1, z ∉ A → b z = 0)
    (sep : ∀ z ∈ A, Pairwise fun i j ↦
      x i z + 1/5 < x j z ∨ x j z + 1/5 < x i z) :
    ∃ d : DepthTranslation, ∀ i z, z ∈ Icc 0 1 → ∀ u ∈ Icc (0:ℝ) 1,
      d.offset (x i z + u/5,z) = label i * b z := by
  classical
  let track (i : Fin n) (p : ℝ × ℝ) := (x i p.2 + p.1/5,p.2)
  let S (i : Fin n) := track i '' (Icc 0 1 ×ˢ A)
  have closed (i) : IsClosed (S i) :=
    ((isCompact_Icc.prod hA).image ((((hx i).comp continuous_snd).add
      (continuous_fst.div_const _)).prodMk continuous_snd)).isClosed
  have disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨⟨u,z⟩,hu,rfl⟩ ⟨⟨v,w⟩,hv,e⟩
    obtain ⟨ex,rfl⟩ := Prod.mk.inj (show (x j w + v/5,w) = (x i z + u/5,z) from e)
    rcases sep _ hu.2 hij with h | h <;> linarith only [ex,h,hu.1.1,hu.1.2,hv.1.1,hv.1.2]
  obtain ⟨w,hw,ew⟩ := exists_weights S closed disj
  let f (p : ℝ × ℝ) := (∑ i, w i p * label i) * b p.2
  have hf : ContDiff ℝ ∞ f :=
    (ContDiff.sum (fun i _ ↦ (hw i).mul contDiff_const)).mul (hb.comp contDiff_snd)
  obtain ⟨δ,hδ,hc⟩ := collar
  refine ⟨⟨f,hf,δ,hδ,fun _ z h ↦ by simp [f,hc z h]⟩,?_⟩
  intro j z hz u hu
  by_cases ha : z ∈ A
  · have mem : (x j z + u/5,z) ∈ S j := ⟨(u,z),⟨hu,ha⟩,rfl⟩
    simp [f,fun i ↦ ew i j _ mem,ite_mul]
  · simp [f,off z hz ha]

/-- At separated depths one shear transports all the horizontal charts. The
two abscissas agree off the region of separation and at the free boundary planes. -/
theorem exists_horizontal_isotopy {n : ℕ} {y x x' : Fin n → ℝ → ℝ}
    (hy : ∀ i, Continuous (y i)) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (hx' : ∀ i, ContDiff ℝ ∞ (x' i)) {A : Set ℝ} (hA : IsCompact A)
    (sep : ∀ z ∈ A, Function.Injective fun i ↦ y i z)
    (off : ∀ i z, z ∉ A → x i z = x' i z)
    (faces : ∀ i z, z = 0 ∨ z = 1 → x i z = x' i z) :
    ∃ I : AmbientIsotopy, ∀ i u z,
      I.endpoint (x i z + u,y i z,z) = (x' i z + u,y i z,z) := by
  classical
  let S (i : Fin n) := (fun z ↦ (y i z,z)) '' A
  have closed (i) : IsClosed (S i) := (hA.image ((hy i).prodMk continuous_id)).isClosed
  have disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,_,e⟩
    obtain ⟨hy,rfl⟩ := Prod.mk.inj e
    exact hij (sep _ hz hy.symm)
  obtain ⟨w,hw,ew⟩ := exists_weights S closed disj
  let speed (p : ℝ × ℝ) := ∑ i, w i p * (x' i p.2 - x i p.2)
  have hs : ContDiff ℝ ∞ speed := ContDiff.sum fun i _ ↦
    (hw i).mul (((hx' i).sub (hx i)).comp contDiff_snd)
  have fixed (v z : ℝ) (hz : z = 0 ∨ z = 1) : speed (v,z) = 0 := by
    simp [speed,fun i ↦ faces i z hz]
  refine ⟨shearIsotopy 0 speed contDiff_const hs (fun v ↦ fixed v 0 (.inl rfl))
    (fun v ↦ fixed v 1 (.inr rfl)),?_⟩
  intro j u z
  have value : speed (y j z,z) = x' j z - x j z := by
    by_cases h : z ∈ A
    · have mem : (y j z,z) ∈ S j := ⟨z,h,rfl⟩
      simp [speed,fun i ↦ ew i j _ mem,ite_mul]
    · simp [speed,fun i ↦ off i z h]
  simp only [AmbientIsotopy.endpoint,shearIsotopy,depthShift,across,Pi.zero_apply,Pi.neg_apply,
    neg_zero,add_zero,one_mul,value]
  congr 1
  ring

/-- A chartwise motion of all the directed, colored bands is a matching of the
two tangles when they contain only bands. -/
theorem ambientIsotopic_of_band_charts {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
    (I : AmbientIsotopy) (e : Fin G.surface.bands ≃ Fin H.surface.bands)
    (ga : G.surface.annuli = 0) (gc : G.surface.coupons = 0)
    (ha : H.surface.annuli = 0) (hc : H.surface.coupons = 0)
    (color : ∀ i, G.bandColor i = H.bandColor (e i))
    (dir : ∀ i, (G.surface.band i).start = (H.surface.band (e i)).start)
    (charts : ∀ i, EqOn (I.endpoint ∘ (G.surface.band i).param)
      (H.surface.band (e i)).param unitSquare) : AmbientIsotopic G H := by
  let : IsEmpty (Fin G.surface.annuli) := ⟨fun i ↦ (i.cast ga).elim0⟩
  let : IsEmpty (Fin G.surface.coupons) := ⟨fun i ↦ (i.cast gc).elim0⟩
  let : IsEmpty (Fin H.surface.annuli) := ⟨fun i ↦ (i.cast ha).elim0⟩
  let : IsEmpty (Fin H.surface.coupons) := ⟨fun i ↦ (i.cast hc).elim0⟩
  exact ⟨I, ⟨{
    bands := e, annuli := Equiv.equivOfIsEmpty _ _, coupons := Equiv.equivOfIsEmpty _ _
    band_surface := fun i ↦ I.image_orientedSupport (fun p hp ↦
      G.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))) (charts i)
    band_bases := fun i ↦ ⟨Equiv.refl _,dir i,SmoothPatch.image_base_of_endpoint (charts i)⟩
    band_color := color
    annulus_surface := isEmptyElim, annulus_direction := isEmptyElim, annulus_color := isEmptyElim
    coupon_surface := isEmptyElim, coupon_bases := isEmptyElim, coupon_attachments := isEmptyElim
    coupon_boundary := isEmptyElim, coupon_color := isEmptyElim }⟩⟩

end

end Turaev94.RibbonGraphs.BraidStrips
