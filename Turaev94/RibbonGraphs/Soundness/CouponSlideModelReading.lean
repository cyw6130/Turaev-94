/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedPadding
public import Turaev94.RibbonGraphs.DiagramRelations

/-!
# Reading an ordered block of crossings

Following one strand past a list of teeth gives the recursive word
`crossRight`. The prefix of teeth already passed stays to the left of each
remaining event, including when teeth have equal signed colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponSlide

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
      S.feature.read = ⟨_,_,crossing sign a (c i)⟩)

include strip

private theorem exists_crossing_block_aux (L R : List ι) (split : L ++ R = xs) :
    ∃ d : Slices D (L.map c ++ a :: R.map c) ((L.map c ++ R.map c) ++ [a]),
      d.events = R.map ev ∧ Related d.readWord ((RibbonWord.id (L.map c)).tensor (crossRight sign a (R.map c))) := by
  induction R generalizing L with
  | nil =>
    let d : Slices D (L.map c ++ a :: [].map c) ((L.map c ++ [].map c) ++ [a]) := (Slices.vertical (D := D) (L.map c ++ [a])).castBoundary rfl
      (by simp only [List.map_nil,List.append_nil])
    refine ⟨d,(Slices.events_castBoundary ..).trans rfl,(Slices.related_castBoundary ..).trans ?_⟩
    exact (Related.mk (.tensorId (L.map c) [a])).symm
  | cons i R ih =>
    obtain ⟨S,he,hl,hr,hf⟩ := strip L i R split
    obtain ⟨d,de,dw⟩ := ih (L++[i]) (by simpa using split)
    let tail : Slices D ((L.map c ++ [c i,a]) ++ R.map c) ((L.map c ++ (i::R).map c) ++ [a]) := d.castBoundary (by simp [List.map_append,List.append_assoc]) (show
      ((((L++[i]).map c) ++ R.map c) ++ [a]) = (L.map c ++ (i::R).map c) ++ [a] by simp)
    obtain ⟨b,be,bw⟩ := Slices.exists_step_read S (L.map c) (R.map c) (crossing sign a (c i)) hl hr hf tail
    let result : Slices D (L.map c ++ a :: (i::R).map c) ((L.map c ++ (i::R).map c) ++ [a]) := b.castBoundary (by simp) rfl
    refine ⟨result,(Slices.events_castBoundary ..).trans (be.trans
      (congrArg₂ List.cons he ((Slices.events_castBoundary ..).trans de))),?_⟩
    have hrw : Related tail.readWord ((RibbonWord.id (L.map c)).tensor
        ((RibbonWord.id [c i]).tensor (crossRight sign a (R.map c)))) := by
      refine (Slices.related_castBoundary d _ _).trans (dw.trans ?_)
      have lift (P : List (SignedColor C)) (eq : P = L.map c ++ [c i]) :
          Related ((RibbonWord.id P).tensor (crossRight sign a (R.map c)))
            ((RibbonWord.id (L.map c)).tensor ((RibbonWord.id [c i]).tensor (crossRight sign a (R.map c)))) := by
        subst P
        exact (((Related.mk (WordEquiv.tensorId (L.map c) [c i])).symm.tensor (.refl _)).trans (reassoc ..))
      exact lift _ (by simp)
    refine (Slices.related_castBoundary ..).trans ?_
    rw [bw]
    exact ((reassoc ..).comp hrw).trans (left_comp ..)

theorem exists_crossing_block :
    ∃ d : Slices D (a :: xs.map c) (xs.map c ++ [a]),
      d.events = xs.map ev ∧ WordEquiv false d.readWord (crossRight sign a (xs.map c)) := by
  obtain ⟨d,he,hw⟩ := exists_crossing_block_aux a sign c ev xs strip [] xs rfl
  exact ⟨d,he,(hw.trans (.mk (.tensorUnitLeft _))).equiv⟩

end Turaev94.RibbonGraphs.CouponSlide
