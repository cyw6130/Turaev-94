/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BraidStrips
public import Turaev94.RibbonGraphs.StripReconstruction.CoreInterpolation
public import Turaev94.RibbonGraphs.StripReconstruction.BendIsotopy
public import Turaev94.RibbonGraphs.Soundness.GeometricModels

/-!
# Reconstruction of event-free braids of horizontal intervals

An ordered family of moving horizontal intervals is relatively ambient isotopic
to the vertical rectangles. During linear interpolation the depths can agree
at positive time only if they agree at the final time. In that case horizontal
separation of the full intervals follows by convexity.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory StandardProjection RibbonWord
open scoped ContDiff

/-- Match every material point of the vertical rectangles to the corresponding
point of a braid of horizontal intervals with ordered centers at every height. -/
theorem BraidStrips.exists_isotopy_of_ordered {n : ℕ} (B : BraidStrips n)
    (order : ∀ z ∈ Icc (0:ℝ) 1, StrictMono (fun i ↦ (i.val : ℝ) + B.horizontal i z)) :
    ∃ I : AmbientIsotopy, ∀ i, EqOn (I.endpoint ∘ rectangleParam i)
      (shiftedParam i (B.horizontal i) (B.depth i)) unitSquare := by
  obtain ⟨δ,pos,_,bot,top⟩ := B.collars
  have top' (i) := top i 1 ⟨by linarith,le_rfl⟩
  have perm : StrictMono B.perm := by
    intro i j lt
    have h := order 1 ⟨zero_le_one,le_rfl⟩ lt
    change (i.val:ℝ) + B.horizontal i 1 < j.val + B.horizontal j 1 at h
    rw [(top' i).1,(top' j).1] at h
    exact_mod_cast h
  let v (i : Fin n) (z : ℝ) : Space := (B.horizontal i z,B.depth i z,0)
  let K (i : Fin n) := (verticalBand i .bottom).support
  have boundary (i) : v i 0 = 0 ∧ v i 1 = 0 := by
    have lo := bot i 0 ⟨le_rfl,pos.le⟩
    have eq := (top' i).1
    rw [show B.perm i = i from congrFun perm.eq_id i] at eq
    simp only [v,lo.1,lo.2,add_eq_left.mp eq,(top' i).2]
    exact ⟨rfl,rfl⟩
  have disj (a : ℝ) (ha : a ∈ Icc 0 1) : Pairwise fun i j ↦ Disjoint
      ((fun p : Space ↦ p + a • v i p.2.2) '' K i) ((fun p : Space ↦ p + a • v j p.2.2) '' K j) := by
    have ordered {i j : Fin n} (hij : i < j) (z : ℝ) (hz : z ∈ Icc 0 1)
        (eq : a * B.depth i z = a * B.depth j z) :
        (i.val:ℝ) + a*B.horizontal i z + 1/5 < j.val + a*B.horizontal j z := by
      have sep₀ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
      rcases eq_or_ne a 0 with rfl | nz
      · linarith
      have sep := B.separated i j hij.ne z hz (mul_left_cancel₀ nz eq)
      have lt := order z hz hij
      change (i.val:ℝ)+ B.horizontal i z < j.val + B.horizontal j z at lt
      rcases sep with sep | sep
      · nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr sep₀),
          mul_pos (lt_of_le_of_ne ha.1 (Ne.symm nz)) (sub_pos.mpr sep),ha.2]
      · linarith
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨⟨x,y,z⟩,hp,rfl⟩ ⟨⟨u,w,t⟩,hq,eq⟩
    have hp' := (mem_verticalBand_iff i .bottom _).mp hp
    have hq' := (mem_verticalBand_iff j .bottom _).mp hq
    have hz := congrArg (fun p : Space ↦ p.2.2) eq
    change t + a*0 = z + a*0 at hz
    obtain rfl := add_right_cancel hz
    obtain ⟨⟨hx,rfl,_⟩,hz⟩ := hp'
    obtain ⟨⟨hu,rfl,_⟩,_⟩ := hq'
    have depth := congrArg (fun p : Space ↦ p.2.1) eq
    change 0 + a*B.depth j t = 0 + a*B.depth i t at depth
    have same := add_left_cancel depth
    have xx := congrArg Prod.fst eq
    change u + a*B.horizontal j t = x + a*B.horizontal i t at xx
    change x ∈ Icc _ _ at hx
    change u ∈ Icc _ _ at hu
    rcases lt_or_gt_of_ne ne with lt | gt
    · linarith only [hx.2,hu.1,ordered lt t hz same.symm,xx]
    · linarith only [hx.1,hu.2,ordered gt t hz same,xx]
  obtain ⟨I,move⟩ := exists_isotopy_of_disjoint_height_translations K
    (fun i ↦ (verticalBand i .bottom).isCompact_support)
    (fun i p hp ↦ ((mem_verticalBand_iff i .bottom p).mp hp).2)
    v (fun i ↦ (B.smooth_horizontal i).prodMk ((B.smooth_depth i).prodMk contDiff_const))
    (fun _ _ ↦ rfl) boundary disj
  refine ⟨I,fun i ⟨x,z⟩ h ↦ ?_⟩
  change I.endpoint (rectangleParam i (x,z)) = _
  rw [move i (rectangleParam i (x,z)) ⟨(x,z),h,rfl⟩,rectangleParam_apply,shiftedParam_apply]
  ext <;> simp [v]

/-- Every event-free complete slicing of a colored braid of moving horizontal
intervals realizes the identity on its signed boundary word. -/
theorem StandardProjection.SlicedProjection.realization_eq_evalInGeom_of_horizontal_bands
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (M : RibbonGraphCategoryData C) {s : List (SignedColor C)} {G : ColoredRibbonSurface C s s}
    {D : StandardProjection G} (d : D.SlicedProjection) (empty : d.slices.events = [])
    (B : BraidStrips s.length) (dir : Fin s.length → Base) (surface : G.surface = B.surface dir) :
    letI := M.category
    letI := M.monoidal
    cast (M.same s s).symm d.realization =
      evalInGeom (R := RibbonGraphCat C) (fun a ↦ a) M.same M.append d.readWord := by
  obtain ⟨P,bc,ac,bot,top,cc⟩ := G
  dsimp only at surface
  subst P
  let G : ColoredRibbonSurface C s s := ⟨B.surface dir,bc,ac,bot,top,cc⟩
  have order (z : ℝ) (hz : z ∈ Icc 0 1) : StrictMono (fun i ↦ (i.val:ℝ)+B.horizontal i z) := by
    intro i j lt
    by_contra! rev
    let delta (w : ℝ) := (i.val:ℝ)+B.horizontal i w-(j.val+B.horizontal j w)
    have cont : Continuous delta := (continuous_const.add (B.smooth_horizontal i).continuous).sub
      (continuous_const.add (B.smooth_horizontal j).continuous)
    obtain ⟨δ,pos,_,lo,_⟩ := B.collars
    have base : delta 0 ≤ 0 := by
      dsimp only [delta]
      rw [(lo i 0 ⟨le_rfl,pos.le⟩).1,(lo j 0 ⟨le_rfl,pos.le⟩).1,add_zero,add_zero]
      exact sub_nonpos.mpr (by exact_mod_cast lt.le)
    obtain ⟨w,hw,zero⟩ := intermediate_value_Icc hz.1 cont.continuousOn
      (show 0 ∈ Icc (delta 0) (delta z) from ⟨base,sub_nonneg.mpr rev⟩)
    have h : w ∈ Icc 0 1 := ⟨hw.1,hw.2.trans hz.2⟩
    let p (k : Fin s.length) : G.surface.CorePoint := ⟨.inl k,w,h⟩
    have x := sub_eq_zero.mp zero
    have eq : G.surface.location (p i) = G.surface.location (p j) := by
      refine Prod.ext ?_ ?_
      swap
      · change (shiftedParam i _ _ (1/2,w)).2.2 = (shiftedParam j _ _ (1/2,w)).2.2
        rw [shiftedParam_apply,shiftedParam_apply]
      change (shiftedParam i _ _ (1/2,w)).1 = (shiftedParam j _ _ (1/2,w)).1
      rw [shiftedParam_apply,shiftedParam_apply]
      change (i.val:ℝ)+B.horizontal i w = j.val+B.horizontal j w at x
      dsimp only
      linarith
    exact lt.ne (Sum.inl.inj (congrArg Sigma.fst (d.location_injective_of_events_eq_nil empty eq)))
  obtain ⟨I,chart⟩ := B.exists_isotopy_of_ordered order
  have input (i : Fin s.length) : strandStart s[i] = dir i ∧ RibbonGraphs.strandColor s[i] = bc i := by
    have he := bot i
    change (if !decide (dir i = .bottom) then SignedColor.down (bc i) else .up (bc i)) = s[i] at he
    rw [← he]
    cases dir i <;> exact ⟨rfl,rfl⟩
  have iso : AmbientIsotopic (verticalTangle s).val G :=
    ambientIsotopic_of_band_charts ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ I (Equiv.refl _) chart
      (fun i ↦ (input i).1) (fun i ↦ (input i).2)
  let := M.category
  let := M.monoidal
  have idWord {a b : List (SignedColor C)} (S : Slices D a b) (nil : S.events = []) :
      HEq S.readWord (RibbonWord.id a) := by
    cases S with
    | vertical => rfl
    | step => cases nil
  rw [show d.readWord = .id s from eq_of_heq (idWord d.slices empty)]
  exact (congrArg (cast (M.same s s).symm) iso.isotopyClass_eq.symm).trans (M.vertical s)

end Turaev94.RibbonGraphs
