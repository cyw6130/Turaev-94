/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStripParam

/-!
# Exhausting joined cores by the original strips

Each parameter on a joined core belongs to a closed strip and each original
strip parameter is attained. The final endpoint on a cyclic chain uses
periodicity to read the same germ from angular parameter zero.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection StackAssembly
open scoped ContDiff Topology

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)}
    {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}

namespace ChainPieces

variable (P : ChainPieces G H)

def joinedStrand (A : JoinedBand G.surface H.surface) : P.stack.surface.Strand := by
  classical
  exact if hc : A.IsClosed G.surface H.surface then .inr (annulusEquiv G H (.inr ⟨A,hc⟩))
    else .inl (bandEquiv G H ⟨A,hc⟩)

def coreChart (A : JoinedBand G.surface H.surface) :
    JoinedBand.CoreChart P A (P.stack.surface.coreCurve (P.joinedStrand A)) := by
  classical
  unfold joinedStrand
  split
  · exact (P.closed_coreChart ⟨A,by assumption⟩).some
  · exact (P.open_coreChart ⟨A,by assumption⟩).some

theorem direction_joinedStrand (A : JoinedBand G.surface H.surface) :
    P.stack.surface.direction (P.joinedStrand A) = 1 := by
  unfold joinedStrand
  split
  · change (if (P.stack.surface.annulus _).increasing then (1:ℝ) else -1) = _
    rw [P.stack_annulus]
    simp only [stackAnnulus,(P.joinedAnnulus_spec _).2.1,ite_true]
  · change (if (P.stack.surface.band _).start = .bottom then (1:ℝ) else -1) = _
    rw [P.stack_band,(P.joinedBand_spec _).1.start]
    rfl

theorem color_joinedStrand (A : JoinedBand G.surface H.surface) :
    StandardProjection.strandColor P.stack (P.joinedStrand A) = A.color G H := by
  unfold joinedStrand
  split
  · change annulusColor G H (annulusEquiv G H _) = _
    simp only [annulusColor,Equiv.symm_apply_apply,Sum.elim_inr]
  · change bandColor G H (bandEquiv G H _) = _
    simp only [bandColor,Equiv.symm_apply_apply]

/-- Parameter of a single directed strip as read in the assembled core. -/
structure StripParameter (b : StackBand G.surface H.surface) (q : P.stack.surface.CorePoint) (z : ℝ) where
  count : ℕ
  count_pos : 0 < count
  index : Fin count
  shift : ℝ
  coordinate : (count:ℝ)*(q.2.val+shift)-index.val = z
  germ : P.stack.surface.coreCurve q.1 =ᶠ[𝓝 q.2.val]
    fun u ↦ (P.band b).param (1/2,(count:ℝ)*(u+shift)-index.val)
  direction : P.stack.surface.direction q.1 = 1
  color : StandardProjection.strandColor P.stack q.1 = (stackBandData G H b).2.2
  interior : z ∈ Ioo (0:ℝ) 1 → P.stack.surface.InteriorParameter q

private theorem exists_point_at (S : RibbonSurface k l) (s : S.Strand) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ (q : S.CorePoint) (shift : ℝ), q.1 = s ∧ q.2.val+shift = t ∧
      (∀ u, S.coreCurve q.1 u = S.coreCurve s (u+shift)) ∧
      (t ∈ Ioo (0:ℝ) 1 → S.InteriorParameter q) := by
  cases s with
  | inl b => exact ⟨⟨.inl b,t,ht⟩,0,rfl,add_zero _,fun u ↦ by rw [add_zero],id⟩
  | inr a =>
    rcases ht.2.lt_or_eq with h|rfl
    · exact ⟨⟨.inr a,t,ht.1,h⟩,0,rfl,add_zero _,fun u ↦ by rw [add_zero],fun _ ↦ trivial⟩
    · exact ⟨⟨.inr a,0,le_rfl,zero_lt_one⟩,1,rfl,zero_add _,fun u ↦
        ((S.annulus a).periodic (1/2) (by norm_num) u).symm,fun _ ↦ trivial⟩

theorem exists_stripParameter (b : StackBand G.surface H.surface) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    ∃ q, Nonempty (P.StripParameter b q z) := by
  let A := joinedComponent G.surface H.surface b
  let F := P.coreChart A
  let j := F.pieces.symm ⟨b,rfl⟩
  have bj : (F.pieces j).val = b := congrArg Subtype.val (F.pieces.apply_symm_apply _)
  let x := ((j.val:ℝ)+z)/F.count
  have hn : 0 < (F.count:ℝ) := by exact_mod_cast F.count_pos
  have hj : (j.val:ℝ)+1 ≤ F.count := by exact_mod_cast j.isLt
  have coord : (F.count:ℝ)*x-j.val = z := by dsimp [x]; field_simp; ring
  have mem : x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hz.1) hn.le,
    (div_le_iff₀ hn).mpr (by linarith [hz.2])⟩
  obtain ⟨q,d,hs,hq,period,inter⟩ := exists_point_at P.stack.surface (P.joinedStrand A) x mem
  refine ⟨q,⟨⟨F.count,F.count_pos,j,d,hq ▸ coord,?_,hs ▸ P.direction_joinedStrand A,
    hs ▸ P.color_joinedStrand A,fun hi ↦ inter ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hi.1) hn,
      (div_lt_iff₀ hn).mpr (by linarith [hi.2])⟩⟩⟩⟩
  have hd : Tendsto (fun u : ℝ ↦ u+d) (𝓝 q.2.val) (𝓝 x) := by
    rw [← hq]
    exact (continuous_id.add continuous_const).continuousAt
  filter_upwards [(F.germ j x (coord ▸ hz)).comp_tendsto hd] with u hu
  rw [period]
  change P.stack.surface.coreCurve (P.joinedStrand A) (u+d) = (P.band (F.pieces j).val).param _ at hu
  rwa [bj] at hu

theorem stripParameter_of_joinedStrand {q : P.stack.surface.CorePoint}
    {A : JoinedBand G.surface H.surface} (hs : q.1 = P.joinedStrand A) :
    ∃ b z, z ∈ Icc (0:ℝ) 1 ∧ Nonempty (P.StripParameter b q z) := by
  let F := P.coreChart A
  have ht : q.2.val ∈ Icc (0:ℝ) 1 := by
    obtain ⟨b|a,t⟩ := q
    · exact t.property
    · exact ⟨t.property.1,t.property.2.le⟩
  obtain ⟨j,hj⟩ := StripChain.exists_strip F.count_pos ht
  let b := (F.pieces j).val
  have hn : 0 < (F.count:ℝ) := by exact_mod_cast F.count_pos
  have hj' : (j.val:ℝ)+1 ≤ F.count := by exact_mod_cast j.isLt
  have hc := congrArg (JoinedBand.color G H) (F.pieces j).property
  refine ⟨b,_,hj,⟨⟨F.count,F.count_pos,j,0,by rw [add_zero],?_,
    hs ▸ P.direction_joinedStrand A,(hs ▸ P.color_joinedStrand A).trans hc.symm,?_⟩⟩⟩
  · rw [congrArg P.stack.surface.coreCurve hs]
    simpa only [add_zero] using F.germ j q.2.val hj
  · intro hi
    change 0 < (F.count:ℝ)*q.2.val-j.val ∧ (F.count:ℝ)*q.2.val-j.val < 1 at hi
    have interior : q.2.val ∈ Ioo (0:ℝ) 1 := by
      constructor <;> by_contra! h
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hn.le h,(Nat.cast_nonneg j.val : 0 ≤ (j.val:ℝ)),hi.1]
      · nlinarith [mul_le_mul_of_nonneg_left h hn.le,hi.2]
    obtain ⟨b|a,t⟩ := q
    · exact interior
    · trivial

end ChainPieces

end

end Turaev94.RibbonGraphs
