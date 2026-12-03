/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainComponents
import all Turaev94.RibbonGraphs.CategoryProofs.ChainComponents
import all Turaev94.RibbonGraphs.CategoryProofs.ChainPatch

/-!
# Core coordinates on open and closed joined components

Retain the ordering and the chart germ at each parameter in the closed strip.
At an internal cut either incident strip computes the germ. On a closed
component the same statement also holds on the last strip at parameter one.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory StripChain
open scoped ContDiff Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}

/-- The local longitudinal parameters of the constituent strips on an assembled
directed core, including their germs at both ends of each strip. -/
structure JoinedBand.CoreChart (P : ChainPieces G H) (A : JoinedBand G.surface H.surface)
    (curve : ℝ → Space) where
  count : ℕ
  count_pos : 0 < count
  pieces : Fin count ≃ A.Pieces G H
  germ : ∀ (j : Fin count) (t : ℝ), (count : ℝ)*t-j.val ∈ Icc (0:ℝ) 1 →
    curve =ᶠ[𝓝 t] fun u ↦ (P.band (pieces j).val).param (1/2,(count : ℝ)*u-j.val)

/-- Assemble the component with its directed core chart in addition to the
surface, base, color-independent orientation, and directed-side data. -/
theorem ChainPieces.exists_component_coreChart (P : ChainPieces G H) (A : JoinedBand G.surface H.surface) :
    (∀ h : ¬ A.IsClosed G.surface H.surface, ∃ B, JoinedBand.PresentsBand (⟨A,h⟩ : OpenComponent G H) B ∧
      Nonempty (JoinedBand.CoreChart P A (fun u ↦ B.param (1/2,u)))) ∧
    (∀ h : A.IsClosed G.surface H.surface, ∃ D, JoinedBand.PresentsAnnulus (⟨A,h⟩ : ClosedComponent G H) D ∧
      D.increasing = true ∧ Nonempty (JoinedBand.CoreChart P A (fun u ↦ D.param (u,1/2)))) := by
  classical
  obtain ⟨n,hn,e,order⟩ := A.exists_ordered_pieces G H
  let Q (i : Fin n) := (P.band (e i).val).toSmoothPatch
  obtain ⟨F,hs,hm,charts,per⟩ := exists_chart_table hn (A.IsClosed G.surface H.surface) Q
    (fun i j h ↦ P.matched _ _ ((order i j).mpr h))
  let T := patch hm hs hn Q charts
  let chart : JoinedBand.CoreChart P A (fun u ↦ T.param (1/2,u)) := {
    count := n
    count_pos := hn
    pieces := e
    germ := fun j t hj ↦ by
      have eq := (unitParam_eventuallyEq hm j ((1/2:ℝ),t) hj).comp_tendsto
        ((continuous_const.prodMk continuous_id).continuousAt (x := t))
      change (fun x ↦ unitParam n F (1/2,x)) =ᶠ[𝓝 t] fun x ↦ (Q j).param (1/2,(n:ℝ)*x-j.val)
      simpa only [Function.comp_def, id_eq, charts] using eq }
  have support : T.support = A.support G.surface H.surface := by
    rw [patch_support]; unfold JoinedBand.support
    conv_rhs => rw [← e.surjective.iUnion_comp]
    exact iUnion_congr fun i ↦ P.support _
  have orient : T.orientedSupport = joinedOrientation G H A := by
    rw [patch_orientedSupport]; unfold joinedOrientation
    conv_rhs => rw [← e.surjective.iUnion_comp]
    exact iUnion_congr fun i ↦ P.orientation _
  have side : (fun t ↦ T.param (1,t)) '' Icc 0 1 = joinedSide G H A := by
    change (fun t ↦ unitParam n F (1,t)) '' Icc 0 1 = _
    rw [unitParam_side hm hn Q charts]; unfold joinedSide
    conv_rhs => rw [← e.surjective.iUnion_comp]
    apply iUnion_congr
    intro i
    have hd := P.direction (e i).val
    simpa only [Band.directedSide,P.start,ite_true] using hd
  have ident {p q : ℝ × ℝ} := P.unitParam_identifications hn e order hm charts (p := p) (q := q)
  constructor
  · intro hc
    have inj : InjOn T.param unitSquare := by
      intro p hp q hq he
      obtain ⟨hw,ht|⟨closed,_⟩⟩ := ident hp hq he
      · exact Prod.ext hw ht
      · exact (hc closed).elim
    let B : Band := ⟨⟨T,inj⟩,.bottom⟩
    refine ⟨B,⟨rfl,support,orient,side,fun a ↦ ?_⟩,⟨chart⟩⟩
    let i : Fin n := if a = .bottom then ⟨0,hn⟩ else ⟨n-1,by omega⟩
    have hi : (n:ℝ)*a.coordinate-i.val = a.coordinate := by
      cases a <;> simp [i,Base.coordinate,Nat.cast_sub (by omega : 1 ≤ n)]
    have ha : (n:ℝ)*a.coordinate-i.val ∈ Icc 0 1 := by
      rw [hi]; cases a <;> norm_num [Base.coordinate]
    have hb : B.base a = (P.band (e i).val).base a := by
      apply image_congr
      intro x _
      change unitParam n F (x,a.coordinate) = _
      rw [unitParam_apply hm i _ ha, charts, hi]
    exact hb.trans ((P.bases _ _).trans (congrArg (fun b : A.Pieces G H ↦ b.val.directedBase G H a)
      (end_of_order (A := ⟨A,hc⟩) hn e order a)))
  · intro hc
    have periodic (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : Periodic (fun t ↦ T.param (x,t)) 1 := by
      intro t
      change param F (x,(n:ℝ)*(t+1)) = param F (x,(n:ℝ)*t)
      simpa only [mul_add,mul_one,Int.cast_natCast] using periodic_param (per hc) x ((n:ℝ)*t)
    have emb : InjOn T.param (Icc 0 1 ×ˢ Ico 0 1) := by
      intro p hp q hq he
      obtain ⟨hw,ht|⟨_,⟨hp',_⟩|⟨hq',_⟩⟩⟩ := ident ⟨hp.1,Ico_subset_Icc_self hp.2⟩
        ⟨hq.1,Ico_subset_Icc_self hq.2⟩ he
      · exact Prod.ext hw ht
      · exact (hp.2.2.ne hp').elim
      · exact (hq.2.2.ne hq').elim
    refine ⟨T.close periodic emb,⟨(T.close_support ..).trans support,
      (T.close_orientedSupport ..).trans orient,(T.close_directedBoundary ..).trans side⟩,rfl,?_⟩
    change Nonempty (JoinedBand.CoreChart P A (fun u ↦ T.param (1-1/2,u)))
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact ⟨chart⟩

end Turaev94.RibbonGraphs
