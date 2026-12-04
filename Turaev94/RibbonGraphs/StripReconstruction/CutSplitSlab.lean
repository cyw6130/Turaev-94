/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitSupport

/-!
# Slab and seam conditions of the cut pieces

The open longitudinal rectangle of a cut band stays on one side of the
plane, and continuity puts its two closed bases in the same closed half.
Consequently the expanded patches lie in the unit slab. Local defining
functions of the parent pull back through compression at every cut point.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory StandardProjection
open scoped ContDiff

noncomputable section

theorem StrandWindow.parameter_mem_Ioo (W : StrandWindow) {u v : ℝ} (hu : u ∈ Icc 0 1)
    (hv : v ∈ Ioo 0 1) : W.parameter (u,v) ∈ Ioo (W.lower u) (W.upper u) := by
  have pos := sub_pos.mpr (W.ordered u hu)
  exact ⟨by dsimp [StrandWindow.parameter]; linarith only [mul_pos hv.1 pos],
    by dsimp [StrandWindow.parameter]; linarith only [mul_pos (sub_pos.mpr hv.2) pos]⟩

namespace RibbonSurface.MaterialCuts

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
  (d : D.SlicedProjection) (i : d.CutIndex) (K : G.surface.MaterialCuts (d.cutHeight i))

/-- Closed lower or upper half-space including the cutting plane. -/
def closedHalf (z : ℝ) : Base → Set Space
  | .bottom => {p | p.2.2 ≤ z}
  | .top => {p | z ≤ p.2.2}

private theorem closed_half_of_open_rectangle (P : SmoothPatch) (z : ℝ)
    (side : (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, (P.param (u,v)).2.2 < z) ∨
      (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, z < (P.param (u,v)).2.2)) :
    P.support ⊆ closedHalf z (pieceHalf P z) := by
  have half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  rintro _ ⟨⟨u,v⟩,dom,rfl⟩
  have mem : v ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact dom.2
  have cont : Continuous (fun t : ℝ ↦ (P.param (u,t)).2.2) :=
    P.smooth.continuous.snd.snd.comp (continuous_const.prodMk continuous_id)
  rcases side with lo | hi
  · simp only [pieceHalf,ite_eq_left (lo _ (Ioo_subset_Icc_self half) _ half)]
    exact closure_minimal (fun x hx ↦ (lo u dom.1 x hx).le) (isClosed_Iic.preimage cont) mem
  · simp only [pieceHalf,ite_eq_right (hi _ (Ioo_subset_Icc_self half) _ half).not_gt]
    exact closure_minimal (fun x hx ↦ (hi u dom.1 x hx).le) (isClosed_Ici.preimage cont) mem

theorem pieceBand_subset_closedHalf (j : K.BandIndex) :
    (K.pieceBand d i j).support ⊆ closedHalf (d.cutHeight i)
      (pieceHalf (K.pieceBand d i j).toSmoothPatch (d.cutHeight i)) := by
  apply closed_half_of_open_rectangle
  cases j with
  | inl b =>
    obtain ⟨b,j⟩ := b
    let W := (K.band b).window j
    rcases (K.band b).window_below_or_above (G.surface.band b).smooth.continuous.snd.snd j with lo | hi
    · exact .inl fun u hu v hv ↦ lo u hu _ (W.parameter_mem_Ioo hu hv)
    · exact .inr fun u hu v hv ↦ hi u hu _ (W.parameter_mem_Ioo hu hv)
  | inr a =>
    obtain ⟨a,j⟩ := a
    let pos := Nat.zero_lt_of_lt j.isLt
    let W := (K.annulus a).annularWindow pos j
    have turn {u : ℝ} (hu : u ∈ Icc 0 1) : 1-u ∈ Icc 0 1 :=
      ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
    rcases (K.annulus a).annularWindow_below_or_above pos j with lo | hi
    · exact .inl fun u hu v hv ↦ lo _ (turn hu) _ (W.parameter_mem_Ioo (turn hu) hv)
    · exact .inr fun u hu v hv ↦ hi _ (turn hu) _ (W.parameter_mem_Ioo (turn hu) hv)

private theorem closed_half_of_patch (P : SmoothPatch) (z : ℝ)
    (side : (∀ p ∈ P.support, p.2.2 < z) ∨ (∀ p ∈ P.support, z < p.2.2)) :
    P.support ⊆ closedHalf z (pieceHalf P z) := by
  apply closed_half_of_open_rectangle
  rcases side with lo | hi
  · exact .inl fun u hu v hv ↦ lo _ ⟨(u,v),⟨hu,Ioo_subset_Icc_self hv⟩,rfl⟩
  · exact .inr fun u hu v hv ↦ hi _ ⟨(u,v),⟨hu,Ioo_subset_Icc_self hv⟩,rfl⟩

theorem compress_pieces_subset_closedHalf (e : Base) :
    compressHeight (offset e) '' (K.pieces d i e).support ⊆ closedHalf (d.cutHeight i) e := by
  intro x hx
  rcases (K.mem_compress_pieces_iff d i e x).mp hx with ((⟨b,hb⟩|⟨a,ha⟩)|⟨q,hq⟩)
  · exact b.property ▸ K.pieceBand_subset_closedHalf d i b.val hb
  · exact a.property ▸ closed_half_of_patch _ _ ((K.annulus a.val.val).annulus_below_or_above_of_count_zero
      a.val.property) ha
  · exact q.property ▸ closed_half_of_patch _ _ (d.coupon_below_or_above_cut i q.val) hq

theorem compress_pieces_subset_support (e : Base) :
    compressHeight (offset e) '' (K.pieces d i e).support ⊆ G.surface.support := by
  rw [← K.union_compress_pieces d i]
  cases e <;> first | exact subset_union_left | exact subset_union_right

/-- Each half, expanded by a factor of two, satisfies the slab condition of a ribbon surface. -/
theorem pieces_in_slab (mid : d.cutHeight i = 1/2) (e : Base) (p : Space)
    (hp : p ∈ (K.pieces d i e).support) : p.2.2 ∈ Icc (0:ℝ) 1 := by
  have mem := mem_image_of_mem (compressHeight (offset e)) hp
  have old := G.surface.in_slab _ (K.compress_pieces_subset_support d i e mem)
  have side := K.compress_pieces_subset_closedHalf d i e mem
  rw [mid] at side
  cases e with
  | bottom =>
    change 0+p.2.2/2 ≤ 1/2 at side
    change 0 ≤ 0+p.2.2/2 ∧ _ at old
    exact ⟨by linarith only [old.1],by linarith only [side]⟩
  | top =>
    change 1/2 ≤ 1/2+p.2.2/2 at side
    change _ ∧ 1/2+p.2.2/2 ≤ 1 at old
    exact ⟨by linarith only [side],by linarith only [old.2]⟩

/-- Restricting the parent's smooth local defining equation and rescaling it
preserves smoothness across all surviving seams in each half. -/
theorem pieces_smooth_seams (e : Base) (p : Space) (hp : p ∈ (K.pieces d i e).support) :
    ∃ (V : Set Space) (g : Space → ℝ), IsOpen V ∧ p ∈ V ∧ ContDiff ℝ ∞ g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ V ∩ (K.pieces d i e).support, g x = 0 := by
  let c := compressHeight (offset e)
  have mem (x : Space) (hx : x ∈ (K.pieces d i e).support) : c x ∈ G.surface.support :=
    K.compress_pieces_subset_support d i e (mem_image_of_mem c hx)
  obtain ⟨V,g,op,inside,sm,reg,zero⟩ := G.surface.smooth_seams _ (mem p hp)
  refine ⟨c ⁻¹' V,g ∘ c,op.preimage (contDiff_compressHeight _).continuous,inside,
    sm.comp (contDiff_compressHeight _),?_,fun x hx ↦ zero _ ⟨hx.1,mem x hx.2⟩⟩
  intro trivialDeriv
  have idcomp : (g ∘ c) ∘ expandHeight (offset e) = g :=
    funext fun y ↦ congrArg g (compressHeight_expandHeight _ y)
  have deriv := congrArg (fun f : Space → ℝ ↦ fderiv ℝ f (c p)) idcomp
  have expand : ContDiff ℝ ∞ (expandHeight (offset e)) := contDiff_const.add expandLinear.contDiff
  rw [fderiv_comp _ ((sm.comp (contDiff_compressHeight _)).differentiable (by decide) _)
    (expand.differentiable (by decide) _),show expandHeight (offset e) (c p) = p from expandHeight_compressHeight ..,
    trivialDeriv,ContinuousLinearMap.zero_comp] at deriv
  exact reg deriv.symm

end RibbonSurface.MaterialCuts

end

end Turaev94.RibbonGraphs
