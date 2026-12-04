/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
import Mathlib.Tactic.Linarith

/-!
# Collared braids with horizontal ribbon fibers

In a local model of a braid move, each height section of a band is a translated
standard interval. The horizontal and depth displacements give a smooth ribbon
surface whenever the intervals are disjoint and reach the prescribed boundary slots.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

noncomputable section

/-- A braid on horizontal intervals, with its endpoint permutation and product collars. -/
structure BraidStrips (n : ℕ) where
  horizontal : Fin n → ℝ → ℝ
  depth : Fin n → ℝ → ℝ
  smooth_horizontal : ∀ i, ContDiff ℝ ∞ (horizontal i)
  smooth_depth : ∀ i, ContDiff ℝ ∞ (depth i)
  perm : Equiv.Perm (Fin n)
  collars : ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
    (∀ i z, z ∈ Icc 0 δ → horizontal i z = 0 ∧ depth i z = 0) ∧
    ∀ i z, z ∈ Icc (1-δ) 1 → (i.val : ℝ) + horizontal i z = (perm i).val ∧ depth i z = 0
  separated : ∀ i j, i ≠ j → ∀ z ∈ Icc (0 : ℝ) 1, depth i z = depth j z →
    (i.val : ℝ) + horizontal i z + 1/5 < j.val + horizontal j z ∨
      (j.val : ℝ) + horizontal j z + 1/5 < i.val + horizontal i z

namespace BraidStrips

variable {n : ℕ} (B : BraidStrips n) (dir : Fin n → Base)

/-- The ribbon rectangle traced by a moving interval. -/
def band (i : Fin n) : Band :=
  shiftedBand i (dir i) _ _ (B.smooth_horizontal i) (B.smooth_depth i)

/-- The finite family of moving bands. -/
def pieces : RibbonPieces where
  bands := n
  coupons := 0
  annuli := 0
  band := B.band dir
  coupon := Fin.elim0
  annulus := Fin.elim0

private theorem mem_pieces (p : Space) :
    p ∈ (B.pieces dir).support ↔ ∃ i, p ∈ (B.band dir i).support := by
  simp only [pieces, RibbonPieces.support, mem_union, mem_iUnion, IsEmpty.exists_iff, or_false]

theorem disjoint_support : Pairwise fun i j ↦ Disjoint (B.band dir i).support
    (B.band dir j).support := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨hi, hz⟩ := (mem_shiftedBand_iff ..).mp hi
  obtain ⟨hj, _⟩ := (mem_shiftedBand_iff ..).mp hj
  have he : B.depth i p.2.2 = B.depth j p.2.2 :=
    (sub_eq_zero.mp hi.2.1).symm.trans (sub_eq_zero.mp hj.2.1)
  rcases B.separated i j hij _ hz he with hl | hr
  · linarith only [hi.1.2, hj.1.1, hl]
  · linarith only [hi.1.1, hj.1.2, hr]

/-- Bottom slots keep their indices and top slots follow the braid permutation. -/
def ends : Fin n × Base ≃ Port n n 0 (fun q ↦ q.elim0) where
  toFun
    | (i, .bottom) => .input i
    | (i, .top) => .output (B.perm i)
  invFun
    | .input i => (i, .bottom)
    | .output j => (B.perm.symm j, .top)
    | .coupon q _ _ => q.elim0
  left_inv := by rintro ⟨i, _ | _⟩ <;> simp
  right_inv := by rintro (i | j | q) <;> first | rfl | exact q.elim0 | simp

private theorem section_at (i j : Fin n) (p : Space) (hz : p.2.2 ∈ Icc 0 1)
    (hx : (i.val : ℝ) + B.horizontal i p.2.2 = j.val) (hy : B.depth i p.2.2 = 0) :
    p ∈ (B.band dir i).support ↔ p ∈ standardInterval j p.2.2 :=
  (shiftedBand_slice i (dir i) _ _ p j hx.symm hy).trans (and_iff_left hz)

private theorem base_at (i j : Fin n) (e : Base)
    (hx : (i.val : ℝ) + B.horizontal i e.coordinate = j.val)
    (hy : B.depth i e.coordinate = 0) :
    (B.band dir i).base e = standardInterval j e.coordinate := by
  have hz : e.coordinate ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
  unfold band
  rw [shiftedBand_base]
  ext ⟨x,y,z⟩
  constructor
  · rintro ⟨hs, (rfl : z = _)⟩
    exact (B.section_at dir i j (x,y,_) hz hx hy).mp hs
  · intro h
    obtain rfl := h.2.2
    exact ⟨(B.section_at dir i j (x,y,_) hz hx hy).mpr h, rfl⟩

/-- The embedded smooth surface of a braid of moving horizontal intervals. -/
def surface : RibbonSurface n n where
  toRibbonPieces := B.pieces dir
  arity q := q.elim0
  ends := B.ends
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by
    obtain ⟨δ,hδ,_,lo,hi⟩ := B.collars
    cases e with
    | bottom =>
      obtain ⟨hx,hy⟩ := lo i 0 ⟨le_rfl,hδ.le⟩
      exact B.base_at dir i i .bottom (by simp only [Base.coordinate, hx, add_zero]) hy
    | top =>
      obtain ⟨hx,hy⟩ := hi i 1 ⟨by linarith,le_rfl⟩
      exact B.base_at dir i _ .top hx hy
  disjoint_bands := B.disjoint_support dir
  disjoint_annuli a := a.elim0
  disjoint_coupons q := q.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p hp := by
    obtain ⟨_,hi⟩ := (B.mem_pieces dir p).mp hp
    exact ((mem_shiftedBand_iff ..).mp hi).2
  smooth_seams p hp := by
    obtain ⟨i,hi⟩ := (B.mem_pieces dir p).mp hp
    let others := ⋃ j : {j : Fin n // j ≠ i}, (B.band dir j.val).support
    have closed : IsClosed others := isClosed_iUnion_of_finite fun j ↦
      (B.band dir j.val).isCompact_support.isClosed
    refine ⟨othersᶜ, heightSheet (B.depth i), closed.isOpen_compl, ?_,
      transverseCoord.contDiff.sub ((B.smooth_depth i).comp contDiff_snd.snd),
      heightSheet_regular _ (B.smooth_depth i) _, ?_⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (B.disjoint_support dir j.property.symm) hi hj
    · rintro q ⟨hout,hq⟩
      obtain ⟨j,hj⟩ := (B.mem_pieces dir q).mp hq
      obtain rfl : j = i := by
        by_contra h
        exact hout (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
      exact ((mem_shiftedBand_iff ..).mp hj).1.2.1
  orientation := by
    refine ⟨fun _ ↦ (0,-1,0), continuousOn_const, ?_, fun a ↦ a.elim0, fun q ↦ q.elim0,
      fun _ _ _ ↦ by norm_num [orientedVolume]⟩
    intro i p _
    change 0 < orientedVolume (fderiv ℝ (shiftedParam i _ _) p _)
      (fderiv ℝ (shiftedParam i _ _) p _) _
    rw [shiftedParam_fderiv i (B.smooth_horizontal i) (B.smooth_depth i)]
    norm_num [orientedVolume, verticalLinear, shiftLinear]
  collars := by
    obtain ⟨δ,hδ,hsmall,lo,hi⟩ := B.collars
    refine ⟨δ,hδ,hsmall,fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [B.mem_pieces]
      apply exists_congr
      intro i
      obtain ⟨hx,hy⟩ := lo i _ hp
      exact B.section_at dir i i p ⟨hp.1,by linarith [hp.2]⟩ (by rw [hx,add_zero]) hy
    · rw [B.mem_pieces, B.perm.surjective.exists (p := fun j ↦ p ∈ standardInterval j p.2.2)]
      exact exists_congr fun i ↦ B.section_at dir i _ p ⟨by linarith [hp.1],hp.2⟩
        (hi i _ hp).1 (hi i _ hp).2

end BraidStrips

end

end Turaev94.RibbonGraphs
