/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.ExtremaCutsWindow
public import Turaev94.RibbonGraphs.ProjectionProofs.CutAssembly
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Turaev94.RibbonGraphs.ProjectionProofs.CutEvolution

/-!
# One-sided cuts at extrema

An isolated extremum has a unique preimage at its picture location. A small
horizontal window excludes the other points of the central cut. Following the
two exterior lists and inserting the local cup or cap gives the entire signed
word on either side.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Filter Set
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem colors_cast_height {u v : ℝ} {R : Set ℝ} (h : u = v) (K : CutContext G u R) :
    (h ▸ K : CutContext G v R).colors = K.colors := by subst v; rfl

private theorem eventually_cut_extremum (hg : D.IsGeneric) (p : G.surface.CorePoint)
    (ev : Event G) (kind : ev = .minimum p ∨ ev = .maximum p) (he : ev.Occurs)
    (crit : (G.surface.tangent p).2 = 0) {σ : ℝ} (unit : σ ≠ 0)
    (acc : 0 < σ * deriv (deriv (G.surface.heightFunction p.1)) p.2.val)
    (L : CutContext G (G.surface.location p).2 (Iio (G.surface.location p).1))
    (R : CutContext G (G.surface.location p).2 (Ioi (G.surface.location p).1)) :
    let z := (G.surface.location p).2
    let V := strandColor G p.1
    let pair := if 0 < σ * G.surface.direction p.1 * (G.surface.tangent p).1 then
      [SignedColor.down V,.up V] else [.up V,.down V]
    ∀ᶠ w in 𝓝 z, w ≠ z → ∃ M : CutContext G w univ,
      M.colors = (L.colors ++ (if σ*z < σ*w then pair else [])) ++ R.colors := by
  let P := G.surface
  let z := (P.location p).2
  let x := (P.location p).1
  have atEvent : z ∈ Icc (ev.lower D) (ev.upper D) := by
    rcases kind with rfl | rfl <;> exact ⟨le_rfl,le_rfl⟩
  have pi : P.InteriorParameter p := by rcases kind with rfl | rfl <;> exact he.1
  have inter := interiorParameter_of_height_off_coupons (D := D) (P.core_height_interior pi)
    (fun q hit ↦ by
      have eq := hg.eq_of_height_mem he (f := .coupon q) trivial atEvent hit
      rcases kind with rfl | rfl <;> cases eq)
  have unique (q : P.CorePoint) (hq : P.location q = P.location p) : q = p := by
    by_contra ne
    rcases lt_or_gt_of_ne (D.separated_depth q p ne hq) with h | h
    · exact (hg.crossing_regular (show P.Overcrossing q p from ⟨hq,h⟩)).2 crit
    · exact (hg.crossing_regular (show P.Overcrossing p q from ⟨hq.symm,h⟩)).1 crit
  let xs := (fun q : P.CorePoint ↦ (P.location q).1) '' {q | (P.location q).2 = z}
  have finite : xs.Finite := (hg.finite_level z).image _
  have nh : (xs \ {x})ᶜ ∈ 𝓝 x :=
    (finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
  obtain ⟨δ,pos,avoid⟩ := (nhds_basis_Icc_pos x).mem_iff.mp nh
  let a := x - δ
  let b := x + δ
  have ax : a < x := sub_lt_self _ pos
  have xb : x < b := lt_add_of_pos_right _ pos
  have onlyX (q : P.CorePoint) (hq : (P.location q).2 = z) (hit : (P.location q).1 ∈ Icc a b) :
      (P.location q).1 = x := by
    by_contra ne
    exact avoid hit ⟨⟨q,hq,rfl⟩,ne⟩
  have left := L.eventually_exists_exterior (a := a) .bottom
    (fun q h ↦ inter q ((L.complete q).mp h).1) (fun q hq eq ↦ by
      have eq' := onlyX q hq (eq.symm ▸ left_mem_Icc.mpr (ax.trans xb).le)
      exact ax.ne (eq.symm.trans eq')) (fun q hq ↦ by
      rw [L.complete]
      change _ ∧ (P.location q).1 < x ↔ (P.location q).1 < a
      refine ⟨fun h ↦ ?_,fun h ↦ ⟨hq,h.trans ax⟩⟩
      by_contra! no
      exact h.2.ne (onlyX q hq ⟨no,(h.2.trans xb).le⟩))
  have right := R.eventually_exists_exterior (a := b) .top
    (fun q h ↦ inter q ((R.complete q).mp h).1) (fun q hq eq ↦ by
      have eq' := onlyX q hq (eq.symm ▸ right_mem_Icc.mpr (ax.trans xb).le)
      exact xb.ne (eq'.symm.trans eq)) (fun q hq ↦ by
      rw [R.complete]
      change _ ∧ x < (P.location q).1 ↔ b < (P.location q).1
      refine ⟨fun h ↦ ?_,fun h ↦ ⟨hq,xb.trans h⟩⟩
      by_contra! no
      exact h.2.ne' (onlyX q hq ⟨(ax.trans h.2).le,no⟩))
  have mid := eventually_exists_cutContext_morse_window D p pi unit ⟨ax,xb⟩
    (fun q hq hit ↦ unique q (Prod.ext (onlyX q hq hit) hq)) crit acc
  filter_upwards [left,right,mid] with w ⟨L',hl⟩ ⟨R',hr⟩ hm hw
  obtain ⟨M',hm⟩ := hm hw
  obtain ⟨T,hT⟩ := CutContext.exists_glued (ax.trans xb).le L' M' R'
  exact ⟨T,hT.trans (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hl hm) hr)⟩

/-- Both one-sided full cuts of a cup or cap read the boundaries prescribed
by its horizontal slice. -/
theorem IsGeneric.eventually_exists_cutContext_extremum (hg : D.IsGeneric) (S : HorizontalSlice D)
    {p : G.surface.CorePoint} (he : S.feature.event = .minimum p ∨ S.feature.event = .maximum p)
    (side : Base) :
    let z := (G.surface.location p).2
    ∀ᶠ w in 𝓝[side.select (Iio z) (Ioi z)] z, ∃ M : CutContext G w univ,
      M.colors = side.select S.bottom S.top := by
  obtain ⟨F,L,R⟩ := S
  cases F with
  | crossing _ _ _ _ _ | coupon _ => rcases he with h | h <;> cases h
  | minimum v occ =>
    obtain rfl : v = p := he.elim Event.minimum.inj (by intro h; cases h)
    let z := (G.surface.location v).2
    have center : (z+z)/2 = z := by ring
    let hl : CutContext G z (Iio (G.surface.location v).1) := center ▸ L
    let hr : CutContext G z (Ioi (G.surface.location v).1) := center ▸ R
    have cuts := eventually_cut_extremum hg v (.minimum v) (.inl rfl) occ
      ((G.surface.deriv_heightFunction v).symm.trans occ.2.deriv_eq_zero) one_ne_zero
      (by simpa using hg.min_nondegenerate v occ) hl hr
    have el : hl.colors = L.colors := colors_cast_height center L
    have er : hr.colors = R.colors := colors_cast_height center R
    cases side <;> filter_upwards [cuts.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with w hh hw
    · obtain ⟨M,hM⟩ := hh (ne_of_lt (show w < (G.surface.location v).2 from hw))
      refine ⟨M,?_⟩
      simp only [one_mul,ite_eq_right (not_lt_of_gt (show w < (G.surface.location v).2 from hw)),el,er] at hM
      dsimp only [Base.select,HorizontalSlice.bottom,LocalFeature.read]
      by_cases h : 0 < G.surface.direction v.1 * (G.surface.tangent v).1 <;>
        simpa only [h,ite_true,ite_false] using hM
    · obtain ⟨M,hM⟩ := hh (ne_of_gt (show (G.surface.location v).2 < w from hw))
      refine ⟨M,?_⟩
      simp only [one_mul,ite_eq_left (show (G.surface.location v).2 < w from hw),el,er] at hM
      let V := strandColor G v.1
      dsimp only [Base.select,HorizontalSlice.top]
      by_cases h : 0 < G.surface.direction v.1 * (G.surface.tangent v).1
      · have read : (LocalFeature.minimum v occ).read = ⟨_,_,.ofGenerator (.cup V)⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_left h]
        rw [read]
        rwa [ite_eq_left h] at hM
      · have read : (LocalFeature.minimum v occ).read = ⟨_,_,RibbonWord.cupNeg V⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_right h]
        rw [read]
        rwa [ite_eq_right h] at hM
  | maximum v occ =>
    obtain rfl : v = p := he.elim (by intro h; cases h) Event.maximum.inj
    let z := (G.surface.location v).2
    have center : (z+z)/2 = z := by ring
    let hl : CutContext G z (Iio (G.surface.location v).1) := center ▸ L
    let hr : CutContext G z (Ioi (G.surface.location v).1) := center ▸ R
    have cuts := eventually_cut_extremum hg v (.maximum v) (.inr rfl) occ
      ((G.surface.deriv_heightFunction v).symm.trans occ.2.deriv_eq_zero) (neg_ne_zero.mpr one_ne_zero)
      (by simpa using hg.max_nondegenerate v occ) hl hr
    have el : hl.colors = L.colors := colors_cast_height center L
    have er : hr.colors = R.colors := colors_cast_height center R
    have ne : G.surface.direction v.1 * (G.surface.tangent v).1 ≠ 0 := by
      apply mul_ne_zero
      · obtain ⟨b | j,t⟩ := v <;> dsimp [RibbonSurface.direction] <;> split <;> norm_num
      · exact fun h ↦ D.regular v (Prod.ext h ((G.surface.deriv_heightFunction v).symm.trans
          occ.2.deriv_eq_zero))
    cases side <;> filter_upwards [cuts.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with w hh hw
    · obtain ⟨M,hM⟩ := hh (ne_of_lt (show w < (G.surface.location v).2 from hw))
      refine ⟨M,?_⟩
      have lower : w < (G.surface.location v).2 := hw
      dsimp only [Base.select,HorizontalSlice.bottom,LocalFeature.read]
      rcases lt_or_gt_of_ne ne with hn | hp
      · simpa [lower,hn,hn.not_gt,el,er] using hM
      · simpa [lower,hp,hp.not_gt,el,er] using hM
    · obtain ⟨M,hM⟩ := hh (ne_of_gt (show (G.surface.location v).2 < w from hw))
      refine ⟨M,?_⟩
      simp only [neg_one_mul,neg_lt_neg_iff,ite_eq_right (not_lt_of_gt (show (G.surface.location v).2 < w from hw)),el,er] at hM
      let V := strandColor G v.1
      dsimp only [Base.select,HorizontalSlice.top]
      by_cases h : 0 < G.surface.direction v.1 * (G.surface.tangent v).1
      · have read : (LocalFeature.maximum v occ).read = ⟨_,_,.ofGenerator (.cap V)⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_left h]
        rw [read]
        exact hM
      · have read : (LocalFeature.maximum v occ).read = ⟨_,_,RibbonWord.capNeg V⟩ := by
          dsimp only [LocalFeature.read]
          rw [ite_eq_right h]
        rw [read]
        exact hM

end Turaev94.RibbonGraphs.StandardProjection
