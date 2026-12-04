/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.EventFree
public import Turaev94.RibbonGraphs.CategoryProofs.BandCollars
import Turaev94.RibbonGraphs.CategoryProofs.ChainInverse
import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryFibers
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Ordered core graphs throughout an event-free strip

Inverting each regular band height gives one smooth space curve over the entire
height interval, including both boundary planes. Two such graphs cannot change
horizontal order without a crossing. Their bottom and top slots therefore agree.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection Function
open scoped ContDiff

/-- A smooth inverse for a band's height on its full material interval. It also
applies to ordinary strands adjacent to a singularity on another band. -/
theorem RibbonSurface.exists_band_height_inverse (G : RibbonSurface k l) (b : Fin G.bands)
    (reg : ∀ u ∈ Icc (0 : ℝ) 1, deriv (G.heightFunction (.inl b)) u ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LeftInvOn g (G.heightFunction (.inl b)) (Icc 0 1) := by
  let h := G.heightFunction (.inl b)
  let F (p : ℝ × ℝ) := (p.1, h p.2)
  have sm : ContDiff ℝ ∞ h := (G.contDiff_projectedCore (.inl b)).snd
  have inj : InjOn h (Icc 0 1) := by
    have distinct {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (lt : x < y)
        (eq : h x = h y) : False := by
      obtain ⟨w,hw,dw⟩ := exists_deriv_eq_zero lt sm.continuous.continuousOn eq
      exact reg w ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩ dw
    intro x hx y hy eq
    exact le_antisymm (not_lt.mp (fun lt ↦ distinct hy hx lt eq.symm))
      (not_lt.mp (fun lt ↦ distinct hx hy lt eq))
  have square : InjOn F unitSquare := by
    intro p hp q hq eq
    have ⟨hx,hz⟩ := Prod.mk.inj eq
    exact Prod.ext hx (inj hp.2 hq.2 hz)
  have rank (p : ℝ × ℝ) (hp : p ∈ unitSquare) : Injective (fderiv ℝ F p) := by
    have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := p) |>.prodMk
      (((sm.differentiable (by decide) p.2).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_snd)
    rw [show fderiv ℝ F p = _ from hd.fderiv]
    intro x y eq
    have hx := congrArg Prod.fst eq
    have hz := congrArg Prod.snd eq
    change deriv h p.2 * x.2 = deriv h p.2 * y.2 at hz
    exact Prod.ext hx (mul_left_cancel₀ (reg p.2 hp.2) hz)
  obtain ⟨g,sg,left⟩ := exists_smooth_square_inverse
    (show ContDiff ℝ ∞ F from contDiff_fst.prodMk (sm.comp contDiff_snd)) square rank
  refine ⟨fun z ↦ (g (0,z)).2, sg.snd.comp (contDiff_const.prodMk contDiff_id), fun x hx ↦ ?_⟩
  exact congrArg Prod.snd ((left (0,x) ⟨left_mem_Icc.mpr zero_le_one,hx⟩).self_of_nhds)

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
  (d : D.SlicedProjection) (empty : d.slices.events = [])

include d empty

private theorem exists_core_graphs :
    ∃ g : Fin G.surface.bands → ℝ → ℝ, (∀ b, ContDiff ℝ ∞ (g b)) ∧
      (∀ b, LeftInvOn (g b) (G.surface.heightFunction (.inl b)) (Icc 0 1)) ∧
      ∀ b z, z ∈ Icc (0 : ℝ) 1 → g b z ∈ Icc 0 1 ∧ G.surface.heightFunction (.inl b) (g b z) = z := by
  have reg (b : Fin G.surface.bands) (u : ℝ) (hu : u ∈ Icc 0 1) :
      deriv (G.surface.heightFunction (.inl b)) u ≠ 0 := by
    let p : G.surface.CorePoint := ⟨.inl b,u,hu⟩
    intro zero
    rcases d.generic.critical_extremum p ((G.surface.deriv_heightFunction p).symm.trans zero) with h | h
    · exact d.not_occurs_of_events_eq_nil empty (.minimum p) h
    · exact d.not_occurs_of_events_eq_nil empty (.maximum p) h
  choose g sg left using fun b ↦ G.surface.exists_band_height_inverse b (reg b)
  refine ⟨g,sg,left,fun b z hz ↦ ?_⟩
  obtain ⟨u,hu,_⟩ := d.existsUnique_height_of_events_eq_nil empty b hz
  rw [← hu,left b u.property]
  exact ⟨u.property,rfl⟩

private theorem exists_slot_equiv (side : Base) :
    ∃ e : Fin (side.slots s.length t.length) ≃ Fin G.surface.bands,
      ∀ i, e i = (G.surface.freeEnd side i).1 := by
  have baseMem (a : Base) : a.coordinate ∈ Icc (0:ℝ) 1 := by cases a <;> norm_num [Base.coordinate]
  have coordInj : Injective Base.coordinate := by
    rintro (_|_) (_|_) h <;> norm_num [Base.coordinate] at *
  let P := G.surface
  let band (i : Fin (side.slots s.length t.length)) := (P.freeEnd side i).1
  have freePoint (i : Fin (side.slots s.length t.length)) :
      P.heightFunction (.inl (band i)) (P.freeEnd side i).2.coordinate = side.coordinate := by
    have mem : (P.band (band i)).param (1/2,(P.freeEnd side i).2.coordinate) ∈
        (P.band (band i)).base (P.freeEnd side i).2 := ⟨1/2,by norm_num,rfl⟩
    exact ((P.base_freeEnd side i) ▸ mem).2.2
  have inj : Injective band := by
    intro i j eq
    have coord := d.height_injOn_of_events_eq_nil empty (band j)
      (baseMem _) (baseMem _)
      ((eq ▸ freePoint i).trans (freePoint j).symm)
    have slot := P.ends.symm.injective (show P.freeEnd side i = P.freeEnd side j from
      Prod.ext eq (coordInj coord))
    cases side <;> cases slot <;> rfl
  have surj : Surjective band := by
    intro b
    obtain ⟨u,hu,_⟩ := d.existsUnique_height_of_events_eq_nil empty b (baseMem side)
    let p : P.CorePoint := ⟨.inl b,u⟩
    obtain ⟨i,hi⟩ := P.exists_freeCorePoint_eq_of_height_eq side p hu
    cases side <;> exact ⟨i,Sum.inl.inj (congrArg Sigma.fst hi)⟩
  exact ⟨Equiv.ofBijective band ⟨inj,surj⟩,fun _ ↦ rfl⟩

omit d empty in
private theorem boundaries_eq_of_no_events {a b : List (SignedColor C)} (S : Slices D a b)
    (h : S.events = []) : a = b := by
  cases S with
  | vertical => rfl
  | step => cases h

/-- With no crossing events, every point of the projected core has a unique material preimage. -/
theorem location_injective_of_events_eq_nil : Injective G.surface.location := by
  intro p q loc
  by_contra ne
  rcases lt_or_gt_of_ne (D.separated_depth p q ne loc) with lt | gt
  · exact d.not_occurs_of_events_eq_nil empty (.crossing p q) ⟨loc,lt⟩
  · exact d.not_occurs_of_events_eq_nil empty (.crossing q p) ⟨loc.symm,gt⟩

/-- Index the bands by their input slots. Each core is a smooth graph of height
and keeps its slot order at every level. At the top it reaches the output with
the same index, including when several neighboring slots carry the same color. -/
theorem exists_ordered_band_graphs_of_events_eq_nil :
    ∃ (e : Fin s.length ≃ Fin G.surface.bands) (γ : Fin s.length → ℝ → Space),
      (∀ i, ContDiff ℝ ∞ (γ i)) ∧
      (∀ i u, u ∈ Icc (0:ℝ) 1 →
        γ i (G.surface.heightFunction (.inl (e i)) u) = G.surface.coreCurve (.inl (e i)) u) ∧
      (∀ z ∈ Icc (0:ℝ) 1, (∀ i, (γ i z).2.2 = z) ∧ StrictMono (fun i ↦ (γ i z).1)) ∧
      ∀ (i : Fin s.length) (side : Base) (j : Fin (side.slots s.length t.length)), i.val = j.val →
        let a := G.surface.freeEnd side j
        γ i side.coordinate = (G.surface.band a.1).param (1/2,a.2.coordinate) := by
  obtain rfl := boundaries_eq_of_no_events d.slices empty
  obtain ⟨g,sg,left,right⟩ := d.exists_core_graphs empty
  obtain ⟨e,he⟩ := d.exists_slot_equiv empty .bottom
  obtain ⟨a,ha⟩ := d.exists_slot_equiv empty .top
  let P := G.surface
  let γ (i : Fin s.length) (z : ℝ) := P.coreCurve (.inl (e i)) (g (e i) z)
  have smooth (i) : ContDiff ℝ ∞ (γ i) := (P.contDiff_coreCurve _).comp (sg _)
  have pos (i) (u : ℝ) (hu : u ∈ Icc 0 1) :
      γ i (P.heightFunction (.inl (e i)) u) = P.coreCurve (.inl (e i)) u :=
    congrArg (P.coreCurve (.inl (e i))) (left (e i) hu)
  have base (side : Base) (i : Fin s.length) (j : Fin (side.slots s.length s.length))
      (eq : e i = (P.freeEnd side j).1) :
      γ i side.coordinate = (P.band (P.freeEnd side j).1).param (1/2,(P.freeEnd side j).2.coordinate) ∧
        γ i side.coordinate ∈ standardInterval j side.coordinate := by
    let v := (P.freeEnd side j).2.coordinate
    have hu : v ∈ Icc 0 1 := by cases h : (P.freeEnd side j).2 <;> simp [v,h,Base.coordinate]
    have mem : P.coreCurve (.inl (e i)) v ∈ standardInterval j side.coordinate := by
      rw [← P.base_freeEnd side j,eq]
      exact ⟨1/2,by norm_num,rfl⟩
    have center := pos i v hu
    rw [show P.heightFunction (.inl (e i)) v = side.coordinate from mem.2.2] at center
    exact ⟨center.trans (congrArg (fun b ↦ (P.band b).param (1/2,v)) eq),center ▸ mem⟩
  have orderedSlots {n : ℕ} {i j : Fin n} {z : ℝ} {x y : Space}
      (hx : x ∈ standardInterval i z) (hy : y ∈ standardInterval j z) (lt : i < j) : x.1 < y.1 := by
    have step : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    linarith only [hx.1.2,hy.1.1,step]
  have bot (i) := base .bottom i i (he i)
  have ordered (z : ℝ) (hz : z ∈ Icc 0 1) : StrictMono (fun i ↦ (γ i z).1) := by
    intro i j lt
    have low := orderedSlots (bot i).2 (bot j).2 lt
    by_contra! high
    let delta (w : ℝ) := (γ i w).1 - (γ j w).1
    have sd : Continuous delta := (smooth i).continuous.fst.sub (smooth j).continuous.fst
    obtain ⟨w,hw,zw⟩ := intermediate_value_Icc hz.1 sd.continuousOn
      (show 0 ∈ Icc (delta 0) (delta z) from ⟨sub_nonpos.mpr low.le,sub_nonneg.mpr high⟩)
    have hw' : w ∈ Icc 0 1 := ⟨hw.1,hw.2.trans hz.2⟩
    let point (k : Fin s.length) : P.CorePoint := ⟨.inl (e k),g (e k) w,(right _ w hw').1⟩
    have abscissa : (γ i w).1 = (γ j w).1 := sub_eq_zero.mp zw
    have same : point i = point j := d.location_injective_of_events_eq_nil empty
      (Prod.ext abscissa ((right (e i) w hw').2.trans (right (e j) w hw').2.symm))
    exact lt.ne (e.injective (Sum.inl.inj (congrArg Sigma.fst same)))
  let perm : Fin s.length ≃ Fin s.length := e.trans a.symm
  have top (i) := base .top i (perm i)
    (show e i = (P.freeEnd .top (perm i)).1 from (a.apply_symm_apply (e i)).symm.trans (ha _))
  have inc : StrictMono perm := by
    intro i j lt
    rcases lt_trichotomy (perm i) (perm j) with h | h | h
    · exact h
    · exact (lt.ne (perm.injective h)).elim
    · exact (not_lt_of_gt (orderedSlots (top j).2 (top i).2 h) (ordered 1 ⟨zero_le_one,le_rfl⟩ lt)).elim
  refine ⟨e,γ,smooth,pos,fun z hz ↦ ⟨fun i ↦ (right _ z hz).2,ordered z hz⟩,?_⟩
  rintro i (_|_) j eq
  · exact Fin.ext eq ▸ (bot i).1
  · have hj : perm i = j := (congrFun inc.eq_id i).trans (Fin.ext eq)
    simpa only [hj] using (top i).1

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
