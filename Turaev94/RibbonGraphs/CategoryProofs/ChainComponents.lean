/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainEmbedding
public import Turaev94.RibbonGraphs.CategoryProofs.ChainClosure

/-!
# Realization of each joined component

Open chains give embedded rectangles with the two surviving bases. Closing
the periodic chart of a cyclic chain gives an embedded annulus. The support,
orientation and directed boundary in each case are those of the original pieces.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory MonoidalCategory StripChain
open scoped ContDiff
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}

/-- Geometric realization of a component with its two original surviving ends. -/
structure JoinedBand.PresentsBand (A : OpenComponent G H) (B : Band) : Prop where
  start : B.start = .bottom
  support : B.support = A.val.support G.surface H.surface
  orientation : B.orientedSupport = joinedOrientation G H A.val
  direction : B.directedSide = joinedSide G H A.val
  bases : ∀ a, B.base a = (endPiece G H A a).val.directedBase G H a

/-- Geometric realization of a closed component as a directed annulus. -/
structure JoinedBand.PresentsAnnulus (A : ClosedComponent G H) (D : Annulus) : Prop where
  support : D.support = A.val.support G.surface H.surface
  orientation : D.orientedSupport = joinedOrientation G H A.val
  direction : D.directedBoundary = joinedSide G H A.val

private theorem end_of_order {A : OpenComponent G H} {n : ℕ} (hn : 0 < n) (e : Fin n ≃ A.val.Pieces G H)
    (order : ∀ i j, StackBand.Step G H (e i).val (e j).val ↔ Next (A.val.IsClosed G.surface H.surface) i j)
    (a : Base) : e (if a = .bottom then ⟨0,hn⟩ else ⟨n-1,by omega⟩) = JoinedBand.endPiece G H A a := by
  apply JoinedBand.eq_endPiece
  cases a
  · intro h
    obtain ⟨b,hs⟩ := (StackBand.baseJoined_start_iff G H _).mp h
    let i := e.symm ⟨b,(hs.joinedComponent_eq G H).trans (e ⟨0,hn⟩).property⟩
    have eq : (e i).val = b := congrArg Subtype.val (e.apply_symm_apply _)
    obtain hj|⟨hc,_⟩ := (order i ⟨0,hn⟩).mp (eq ▸ hs)
    · change 0 = i.val+1 at hj; omega
    · exact A.property hc
  · intro h
    obtain ⟨b,hs⟩ := (StackBand.baseJoined_terminal_iff G H _).mp h
    let j := e.symm ⟨b,(hs.joinedComponent_eq G H).symm.trans (e ⟨n-1,by omega⟩).property⟩
    have eq : (e j).val = b := congrArg Subtype.val (e.apply_symm_apply _)
    obtain hj|⟨hc,_⟩ := (order ⟨n-1,by omega⟩ j).mp (eq ▸ hs)
    · change j.val = n-1+1 at hj; omega
    · exact A.property hc

private theorem realize_component (P : ChainPieces G H) (A : JoinedBand G.surface H.surface) :
    (∀ h : ¬ A.IsClosed G.surface H.surface, ∃ B, JoinedBand.PresentsBand (⟨A,h⟩ : OpenComponent G H) B) ∧
    (∀ h : A.IsClosed G.surface H.surface, ∃ D, JoinedBand.PresentsAnnulus (⟨A,h⟩ : ClosedComponent G H) D) := by
  classical
  obtain ⟨n,hn,e,order⟩ := A.exists_ordered_pieces G H
  let Q (i : Fin n) := (P.band (e i).val).toSmoothPatch
  obtain ⟨F,hs,hm,charts,per⟩ := exists_chart_table hn (A.IsClosed G.surface H.surface) Q
    (fun i j h ↦ P.matched _ _ ((order i j).mpr h))
  let T := patch hm hs hn Q charts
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
    refine ⟨B,rfl,support,orient,side,fun a ↦ ?_⟩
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
    exact ⟨T.close periodic emb,(T.close_support ..).trans support,
      (T.close_orientedSupport ..).trans orient,(T.close_directedBoundary ..).trans side⟩

theorem JoinedBand.exists_presenting_band (A : OpenComponent G H) :
    ∃ B, JoinedBand.PresentsBand A B :=
  (realize_component (nonempty_chainPieces G H).some A.val).1 A.property

theorem JoinedBand.exists_presenting_annulus (A : ClosedComponent G H) :
    ∃ D, JoinedBand.PresentsAnnulus A D :=
  (realize_component (nonempty_chainPieces G H).some A.val).2 A.property

end Turaev94.RibbonGraphs
