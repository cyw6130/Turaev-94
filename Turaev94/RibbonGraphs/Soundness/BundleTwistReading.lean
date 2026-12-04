/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelReading

/-!
# Reading a strand returning across a block

The return crosses the rightmost remaining slot first. Appending the crossing
at the leftmost slot after its tail realizes the recursion defining `crossLeft`.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BundleTwist

open CategoryTheory StandardProjection RibbonWord SlicedDiagram

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem reassoc {p q r s u v : List (SignedColor C)}
    (x : RibbonWord p q) (y : RibbonWord r s) (z : RibbonWord u v) :
    Related ((x.tensor y).tensor z) (x.tensor (y.tensor z)) := by
  have uncast {p q r s : List (SignedColor C)} (w : RibbonWord p q) (h : p = r) (k : q = s) :
      Related (w.castBoundary h k) w := by subst r s; exact .refl _
  exact (uncast _ _ _).symm.trans (.mk (.tensorAssoc ..))

variable {ι : Type*} (a : SignedColor C) (sign : CrossingSign) (c : ι → SignedColor C)
    (ev : ι → Event G) (xs : List ι)
    (strip : ∀ L i R, L ++ i :: R = xs → ∃ S : HorizontalSlice D, S.feature.event = ev i ∧
      S.leftContext.colors = L.map c ∧ S.rightContext.colors = R.map c ∧
      S.feature.read = ⟨_,_,crossing sign (c i) a⟩)

include strip

private theorem exists_return_block_aux (L R : List ι) (split : L ++ R = xs) :
    ∃ d : Slices D ((L.map c ++ R.map c) ++ [a]) (L.map c ++ a :: R.map c),
      d.events = (R.map ev).reverse ∧
        Related d.readWord ((RibbonWord.id (L.map c)).tensor (crossLeft sign a (R.map c))) := by
  induction R generalizing L with
  | nil =>
    let d : Slices D ((L.map c ++ [].map c) ++ [a]) (L.map c ++ a :: [].map c) :=
      (Slices.vertical (D := D) (L.map c ++ [a])).castBoundary (by simp) rfl
    exact ⟨d,(Slices.events_castBoundary ..).trans rfl,(Slices.related_castBoundary ..).trans
      (Related.mk (.tensorId (L.map c) [a])).symm⟩
  | cons i R ih =>
    obtain ⟨S,he,hl,hr,hf⟩ := strip L i R split
    obtain ⟨d,de,dw⟩ := ih (L++[i]) (by simpa using split)
    obtain ⟨b,be,bw⟩ := Slices.exists_step_read S (L.map c) (R.map c) (crossing sign (c i) a)
      hl hr hf (.vertical _)
    let lower : Slices D ((L.map c ++ (i::R).map c) ++ [a]) ((L.map c ++ [c i,a]) ++ R.map c) :=
      d.castBoundary (by simp) (by simp)
    let upper : Slices D ((L.map c ++ [c i,a]) ++ R.map c) (L.map c ++ a :: (i::R).map c) :=
      b.castBoundary rfl (by simp)
    refine ⟨lower.append upper,?_,?_⟩
    · have le : lower.events = (R.map ev).reverse := (Slices.events_castBoundary ..).trans de
      have ue : upper.events = [ev i] := (Slices.events_castBoundary ..).trans
        (be.trans (congrArg (fun k ↦ [k]) he))
      rw [Slices.events_append,le,ue,List.map_cons,List.reverse_cons]
    · have lift (P : List (SignedColor C)) (eq : P = L.map c ++ [c i]) :
          Related ((RibbonWord.id P).tensor (crossLeft sign a (R.map c)))
            ((RibbonWord.id (L.map c)).tensor ((RibbonWord.id [c i]).tensor (crossLeft sign a (R.map c)))) := by
        subst P
        exact (((Related.mk (WordEquiv.tensorId (L.map c) [c i])).symm.tensor (.refl _)).trans (reassoc ..))
      have lo := (Slices.related_castBoundary d (show _ = ((L.map c ++ (i::R).map c) ++ [a]) by simp)
        (show _ = ((L.map c ++ [c i,a]) ++ R.map c) by simp)).trans (dw.trans (lift _ (by simp)))
      have up : Related upper.readWord ((RibbonWord.id (L.map c)).tensor ((crossing sign (c i) a).tensor (.id (R.map c)))) := by
        refine (Slices.related_castBoundary b _ _).trans ?_
        rw [bw]
        exact (Related.mk (.compId _)).trans (reassoc ..)
      exact (Related.mk (lower.append_readWord upper)).trans ((lo.comp up).trans (left_comp ..))

theorem exists_return_block :
    ∃ d : Slices D (xs.map c ++ [a]) (a :: xs.map c), d.events = (xs.map ev).reverse ∧
      WordEquiv false d.readWord (crossLeft sign a (xs.map c)) := by
  obtain ⟨d,he,hw⟩ := exists_return_block_aux a sign c ev xs strip [] xs rfl
  exact ⟨d,he,(hw.trans (.mk (.tensorUnitLeft _))).equiv⟩

end Turaev94.RibbonGraphs.BundleTwist
