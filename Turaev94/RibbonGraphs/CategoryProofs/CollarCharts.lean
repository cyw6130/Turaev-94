/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.BandCollars
import Turaev94.RibbonGraphs.CategoryProofs.CollarOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inverting a band chart on a free collar

Projection onto the width and height coordinates has invertible derivative
at every parameter point of a free base. Local inversion and compactness
give one inverse across the whole base, including the two corners. On a
shorter physical collar this inverse lands in the original closed square.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter
open scoped ContDiff Topology

/-- The edge of the parameter square belonging to a base. -/
def Base.edge (e : Base) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ {e.coordinate}

private theorem Base.edge_subset (e : Base) : e.edge ⊆ unitSquare := by
  rintro ⟨x,z⟩ ⟨hx,rfl⟩
  exact ⟨hx, by cases e <;> norm_num [Base.coordinate]⟩

/-- The width and height coordinates of a patch in the boundary picture plane. -/
def SmoothPatch.widthHeight (P : SmoothPatch) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((P.param q).1,(P.param q).2.2)

namespace RibbonSurface

variable (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l))

private theorem mem_free_base {p : ℝ × ℝ} (hp : p ∈ (G.freeEnd e i).2.edge) :
    (G.band (G.freeEnd e i).1).param p ∈ standardInterval i e.coordinate := by
  rw [← G.base_freeEnd]
  exact ⟨p.1,hp.1,congrArg (G.band (G.freeEnd e i).1).param (Prod.ext rfl hp.2.symm)⟩

private theorem exists_free_chart_inverse :
    let B := G.band (G.freeEnd e i).1
    let E := (G.freeEnd e i).2.edge
    ∃ (U : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ),
      IsOpen U ∧ E ⊆ U ∧ LeftInvOn g B.widthHeight U ∧
        ∀ p ∈ E, ContDiffAt ℝ ∞ g (B.widthHeight p) := by
  let B := G.band (G.freeEnd e i).1
  let E := (G.freeEnd e i).2.edge
  have hE : IsCompact E := isCompact_Icc.prod isCompact_singleton
  have hf : ContDiff ℝ ∞ B.widthHeight := B.smooth.fst.prodMk B.smooth.snd.snd
  have injective : InjOn B.widthHeight E := by
    intro p hp q hq he
    have py := (mem_free_base G e i hp).2.1
    have qy := (mem_free_base G e i hq).2.1
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact B.embedding ((Base.edge_subset _) hp) ((Base.edge_subset _) hq)
      (Prod.ext h₁ (Prod.ext (py.trans qy.symm) h₂))
  have linear (p : ℝ × ℝ) (hp : p ∈ E) :
      ∃ D : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt B.widthHeight D.toContinuousLinearMap p := by
    have hs := (B.smooth.differentiable (by decide) p).hasFDerivAt
    let L := fderiv ℝ B.param p
    let xy := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
    let D := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp L).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (xy.comp L))
    have D' : HasFDerivAt B.widthHeight D p := hs.fst.prodMk hs.snd.snd
    obtain ⟨d,hd,ht⟩ := G.exists_tangent_collar e
    have depth := ht (G.freeEnd e i).1 p ((Base.edge_subset _) hp)
      (by rw [(mem_free_base G e i hp).2.2, sub_self, abs_zero]; exact hd)
    have inj : Injective D := by
      intro u v h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      exact B.immersion p (Base.edge_subset _ hp)
        (Prod.ext h₁ (Prod.ext ((depth u).trans (depth v).symm) h₂))
    exact ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv, D'⟩
  have localInj (p : ℝ × ℝ) (hp : p ∈ E) : ∃ u ∈ 𝓝 p, InjOn B.widthHeight u := by
    obtain ⟨D,hD⟩ := linear p hp
    let Φ := hf.contDiffAt.toOpenPartialHomeomorph B.widthHeight hD (by decide)
    exact ⟨Φ.source, Φ.open_source.mem_nhds (hf.contDiffAt.mem_toOpenPartialHomeomorph_source hD _),
      Φ.injOn⟩
  obtain ⟨U,hU,hEU,hinj⟩ := injective.exists_isOpen_superset hE (fun _ _ ↦ hf.continuous.continuousAt) localInj
  refine ⟨U,invFunOn B.widthHeight U,hU,hEU,hinj.leftInvOn_invFunOn,fun p hp ↦ ?_⟩
  obtain ⟨D,hD⟩ := linear p hp
  apply (hf.contDiffAt.to_localInverse hD (by decide)).congr_of_eventuallyEq
  apply (hf.contDiffAt.hasStrictFDerivAt hD (by decide)).localInverse_unique
  filter_upwards [hU.mem_nhds (hEU hp)] with q hq using hinj.leftInvOn_invFunOn hq

/-- A single change from physical coordinates back to the band chart is smooth along the
entire free interval and parametrizes a full rectangle on its inward side. -/
theorem exists_freeEnd_collar_chart :
    let B := G.band (G.freeEnd e i).1
    ∃ (g : ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧
      (∀ p ∈ (G.freeEnd e i).2.edge, ContDiffAt ℝ ∞ g (B.widthHeight p) ∧ g (B.widthHeight p) = p) ∧
      ∀ p : Space, p.2.2 ∈ Icc 0 1 → |p.2.2 - e.coordinate| < δ →
        p ∈ standardInterval i p.2.2 →
          g (p.1,p.2.2) ∈ unitSquare ∧ B.param (g (p.1,p.2.2)) = p := by
  let B := G.band (G.freeEnd e i).1
  let E := (G.freeEnd e i).2.edge
  obtain ⟨U,g,hU,hE,hinv,hsmooth⟩ := exists_free_chart_inverse G e i
  let X : Set Space := {p | p.1 ∈ Icc ((i.val : ℝ)+1-1/10) (i.val+1+1/10) ∧ p.2.1 = 0}
  have hX : IsClosed X :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  let K := (unitSquare \ U) ∩ B.param ⁻¹' X
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).diff hU).inter_right (hX.preimage B.smooth.continuous)
  let f (p : ℝ × ℝ) := |(B.param p).2.2 - e.coordinate|
  have hf : Continuous f := (B.smooth.continuous.snd.snd.sub continuous_const).abs
  have positive (p : ℝ × ℝ) (hp : p ∈ K) : 0 < f p := by
    apply abs_pos.mpr
    intro hz
    have hslot : B.param p ∈ standardInterval i e.coordinate := ⟨hp.2.1,hp.2.2,sub_eq_zero.mp hz⟩
    obtain ⟨u,hu,he⟩ := (G.base_freeEnd e i).symm ▸ hslot
    have edge : (u,(G.freeEnd e i).2.coordinate) ∈ E := ⟨hu,rfl⟩
    exact hp.1.2 ((B.embedding (Base.edge_subset _ edge) hp.1.1 he) ▸ hE edge)
  obtain ⟨d,hd,hgap⟩ := hK.exists_forall_le' hf.continuousOn positive
  obtain ⟨a,ha,hband⟩ := G.exists_freeEnd_collar e i
  refine ⟨g,min d a,lt_min hd ha, fun p hp ↦ ⟨hsmooth p hp,hinv (hE hp)⟩, ?_⟩
  intro p hz hp hi
  obtain ⟨q,hq,he⟩ := (hband p hz (hp.le.trans (min_le_right ..)) hi).1
  have hqU : q ∈ U := by
    by_contra hn
    have hx : B.param q ∈ X := he ▸ show p ∈ X from ⟨hi.1,hi.2.1⟩
    have h' := hgap q ⟨⟨hq,hn⟩,hx⟩
    change d ≤ |(B.param q).2.2 - e.coordinate| at h'
    rw [he] at h'
    exact (hp.trans_le (min_le_left ..)).not_ge h'
  have proj : B.widthHeight q = (p.1,p.2.2) := congrArg (fun x : Space ↦ (x.1,x.2.2)) he
  rw [← proj,hinv hqU]
  exact ⟨hq,he⟩

end RibbonSurface

end Turaev94.RibbonGraphs
