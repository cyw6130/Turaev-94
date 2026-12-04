/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutHeights
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStacking
public import Turaev94.RibbonGraphs.Soundness.GeometricEvaluation
import Turaev94.RibbonGraphs.ProjectionProofs.MorseToSliced
import Turaev94.RibbonGraphs.ProjectionProofs.CutEvolution

/-!
# Splitting the sliced word at a geometric cut

At the cut before a given event the upper sublist starts with that event's
horizontal slice. Its source word is the signed color list of the entire cut
fiber. Appending the two sublists recovers the original slices exactly.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set Filter CategoryTheory MonoidalCategory RibbonWord
open scoped Topology

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem split_before {a b : List (SignedColor C)} (S : Slices D a b) (k : ℕ)
    (hk : k < S.events.length) :
    ∃ (F : HorizontalSlice D) (L : Slices D a F.bottom) (U : Slices D F.top b),
      S = L.append (.step F U) ∧ L.events = S.events.take k ∧ F.feature.event = S.events[k] := by
  induction S generalizing k with
  | vertical => exact (Nat.not_lt_zero _ hk).elim
  | step F tail ih =>
    cases k with
    | zero => exact ⟨F,.vertical _,tail,rfl,rfl,rfl⟩
    | succ k =>
      obtain ⟨H,L,U,eq,events,hit⟩ := ih k (Nat.lt_of_succ_lt_succ hk)
      exact ⟨H,.step F L,U,congrArg (Slices.step F) eq,congrArg (F.feature.event :: ·) events,hit⟩

private theorem cuts_below (gen : D.IsGeneric) (S : HorizontalSlice D) :
    ∀ᶠ w in 𝓝[<] (S.feature.event.lower D), ∃ M : CutContext G w univ, M.colors = S.bottom := by
  cases h : S.feature.event with
  | crossing p q => exact gen.eventually_exists_cutContext_crossing S h .bottom
  | minimum p => exact gen.eventually_exists_cutContext_extremum S (.inl h) .bottom
  | maximum p => exact gen.eventually_exists_cutContext_extremum S (.inr h) .bottom
  | coupon q => exact gen.eventually_exists_cutContext_coupon S h .bottom

/-- The two sublists of a complete slicing meet at exactly the signed colors read
from any full cut in the selected gap. -/
theorem SlicedProjection.exists_slices_at_cut (d : D.SlicedProjection) (i : d.CutIndex)
    {z : ℝ} (hz : z ∈ d.cutGap i) (M : CutContext G z univ) :
    ∃ (L : Slices D s M.colors) (U : Slices D M.colors t),
      d.slices = L.append U ∧ L.events = d.slices.events.take (i.val+1) ∧
      U.events = d.slices.events.drop (i.val+1) := by
  have hi := i.isLt
  have klt : i.val+1 < d.slices.events.length := by omega
  obtain ⟨F,L,T,eq,events,hit⟩ := split_before d.slices (i.val+1) klt
  have gap : z < F.feature.event.lower D := hit ▸ hz.2
  have below : ∀ᶠ w in 𝓝[<] (F.feature.event.lower D), w ∈ Ioo z (F.feature.event.lower D) :=
    Ioo_mem_nhdsLT gap
  obtain ⟨w,hw,N,colors⟩ := (below.and (cuts_below d.generic F)).exists
  have inGap : w ∈ d.cutGap i := ⟨hz.1.trans hw.1, hit ▸ hw.2⟩
  have same := (d.generic.colors_eq_of_no_event hw.1.le (d.cutGap_subset_interior i hz).1
    (d.cutGap_subset_interior i inGap).2 (fun y hy ↦ d.not_mem_event_interval_of_mem_cutGap i
      ⟨hz.1.trans_le hy.1,hy.2.trans_lt inGap.2⟩) M N).trans colors
  let U := Slices.step F T
  have rem : U.events = d.slices.events.drop (i.val+1) := by
    have both := congrArg Slices.events eq
    rw [Slices.events_append,events] at both
    exact List.append_cancel_left ((List.take_append_drop (i.val+1) d.slices.events).trans both).symm
  exact same.symm ▸ ⟨L,U,eq,events,rem⟩

/-- A nonempty lower slice list carries its own terminal identity. Its literal
composite with any upper word therefore differs from the read word of every
slice list, including lists on a different geometric representative. -/
theorem Slices.comp_readWord_ne_readWord {a b c r w : List (SignedColor C)}
    {H : ColoredRibbonSurface C r w} {E : StandardProjection H}
    (L : Slices D a b) (U : RibbonWord b c) (S : Slices E a c) (nonempty : L.events ≠ []) :
    L.readWord.comp U ≠ S.readWord := by
  let nested {x y : List (SignedColor C)} (w : RibbonWord x y) :=
    match w with
    | .comp (.comp _ _) _ => true
    | _ => false
  have flat {x y : List (SignedColor C)} (T : Slices E x y) : nested T.readWord = false := by
    cases T <;> rfl
  cases L with
  | vertical => exact (nonempty rfl).elim
  | step F rest =>
    intro eq
    exact Bool.noConfusion (show true = false from (congrArg nested eq).trans (flat S))

/-- Geometric evaluation of appended slices uses only the category identity and
associativity laws. -/
theorem Slices.evalInGeom_append {R : Type*} [Category.{max u v} R] [MonoidalCategory R]
    (obj : List (SignedColor C) → R) (same : ∀ a b, (obj a ⟶ obj b) = RibbonGraphHom C a b)
    (append : ∀ a b, obj a ⊗ obj b = obj (a ++ b)) {a b c : List (SignedColor C)}
    (L : Slices D a b) (U : Slices D b c) :
    evalInGeom obj same append (L.append U).readWord =
      evalInGeom obj same append L.readWord ≫ evalInGeom obj same append U.readWord := by
  induction L with
  | vertical => exact (Category.id_comp _).symm
  | step S tail ih =>
    change _ ≫ evalInGeom obj same append (tail.append U).readWord = (_ ≫ _) ≫ _
    rw [ih,Category.assoc]

end Turaev94.RibbonGraphs.StandardProjection
