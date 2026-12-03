/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.BendCollar

/-!
# Colored cup and cap surfaces with quadratic core height

Each surface has one planar band. Its two ends have the incidence and signed labels
of the corresponding elementary bend.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.QuadraticBend

open CategoryTheory Set

noncomputable section

theorem cap_height_bounds (dir : Base) {p : Space} (hp : p ∈ (capBand dir).support) :
    p.2.2 ∈ Icc 0 (3/10) := by
  have h := height_bounds dir ((mem_cap_iff dir p).1 hp)
  change 1 - p.2.2 ∈ Icc (7/10) 1 at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem cap_collar (dir : Base) (p : Space) (hz : p.2.2 ∈ Icc 0 (1/50)) :
    p ∈ (capBand dir).support ↔ ∃ i : Fin 2, p ∈ standardInterval i p.2.2 := by
  rw [mem_cap_iff, cup_collar _ _ (show 1-p.2.2 ∈ Icc (1-1/50) 1 from
    ⟨by linarith [hz.2], by linarith [hz.1]⟩)]
  simp_rw [Bend.reflect_interval]
  change (∃ i : Fin 2, p ∈ standardInterval i.rev (1-(1-p.2.2))) ↔ _
  rw [sub_sub_cancel]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by rwa [Fin.rev_rev]⟩⟩

/-- Assemble the quadratic chart with the incidence of either elementary bend. -/
def surface {k l : ℕ} (f z : ℝ) (hf : f ≠ 0) (dir : Base)
    (ends : Fin 1 × Base ≃ Port k l 0 (fun q ↦ q.elim0))
    (bases : ∀ (b : Fin 1) e, (band f z hf dir).base e =
      match ends (b,e) with
      | .input i => standardInterval i 0
      | .output j => standardInterval j 1
      | .coupon c _ _ => c.elim0)
    (bounds : ∀ p ∈ (band f z hf dir).support, p.2.2 ∈ Icc 0 1)
    (lower : ∀ p : Space, p.2.2 ∈ Icc 0 (1/50) →
      (p ∈ (band f z hf dir).support ↔ ∃ i : Fin k, p ∈ standardInterval i p.2.2))
    (upper : ∀ p : Space, p.2.2 ∈ Icc (1-1/50) 1 →
      (p ∈ (band f z hf dir).support ↔ ∃ j : Fin l, p ∈ standardInterval j p.2.2)) :
    RibbonSurface k l where
  toRibbonPieces := Bend.pieces (band f z hf dir)
  arity c := c.elim0
  ends := ends
  interval c := c.elim0
  ordered c := c.elim0
  base_eq b e := by
    cases h : ends (b,e) with
    | input i => simpa only [h] using bases b e
    | output i => simpa only [h] using bases b e
    | coupon c => exact c.elim0
  disjoint_bands := fun i j h ↦ (h (Subsingleton.elim (α := Fin 1) i j)).elim
  disjoint_annuli i := i.elim0
  disjoint_coupons i := i.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p hp := bounds p (Bend.pieces_support _ ▸ hp)
  smooth_seams p _ := by
    refine ⟨univ, transverseCoord, isOpen_univ, trivial, transverseCoord.contDiff, ?_, ?_⟩
    · rw [transverseCoord.hasFDerivAt.fderiv]
      exact fun h ↦ one_ne_zero (DFunLike.congr_fun h (0,1,0))
    · rintro _ ⟨_, hp⟩
      rw [Bend.pieces_support] at hp
      obtain ⟨_,_,rfl⟩ := hp
      rfl
  orientation := ⟨fun _ ↦ (0,-1,0), continuousOn_const, fun _ _ hp ↦ jacobian_pos hf hp,
    fun a ↦ a.elim0, fun c ↦ c.elim0, fun _ _ _ ↦ by norm_num [orientedVolume]⟩
  collars := ⟨1/50, by norm_num, by norm_num, fun p h ↦ by rw [Bend.pieces_support]; exact lower p h,
    fun p h ↦ by rw [Bend.pieces_support]; exact upper p h⟩

def cupSurface (dir : Base) : RibbonSurface 0 2 :=
  surface 1 1 one_ne_zero dir Bend.cupEnds (fun _ e ↦ cup_base dir e)
    (fun _ h ↦ ⟨(by norm_num : (0:ℝ) ≤ 7/10).trans (height_bounds dir h).1, (height_bounds dir h).2⟩)
    (fun _ hz ↦ ⟨fun h ↦ by linarith [(height_bounds dir h).1, hz.2], fun ⟨i,_⟩ ↦ i.elim0⟩)
    (cup_collar dir)

def capSurface (dir : Base) : RibbonSurface 2 0 :=
  surface (-1) 0 (neg_ne_zero.mpr one_ne_zero) dir Bend.capEnds (fun _ e ↦ cap_base dir e)
    (fun _ h ↦ ⟨(cap_height_bounds dir h).1, (cap_height_bounds dir h).2.trans (by norm_num)⟩)
    (cap_collar dir)
    (fun _ hz ↦ ⟨fun h ↦ by linarith [(cap_height_bounds dir h).2, hz.1], fun ⟨i,_⟩ ↦ i.elim0⟩)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The positive coevaluation band, directed from its left upper end. -/
def coloredCup (V : C) : ColoredRibbonTangle C [] [.down V, .up V] :=
  ⟨{ (Bend.coloredCup V .bottom).val with surface := cupSurface .bottom }, rfl⟩

/-- The positive evaluation band, directed from its left lower end. -/
def coloredCap (V : C) : ColoredRibbonTangle C [.up V, .down V] [] :=
  ⟨{ (Bend.coloredCap V .top).val with surface := capSurface .top }, rfl⟩

end

end Turaev94.RibbonGraphs.QuadraticBend
