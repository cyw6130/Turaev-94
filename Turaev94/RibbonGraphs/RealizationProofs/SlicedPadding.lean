/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedNeighbors
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedWords
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedAssembly

/-!
# Assembling horizontal events with ordinary strands on either side

Geometric preservation of each local word and the two neighboring cut lists
transports a whole list of slices. The transported word is equivalent, with
coupon moves disabled, to the original word tensored with identity strands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.Slices

open CategoryTheory SlicedDiagram

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v a b c : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {D : StandardProjection G} {P : StandardProjection H}

theorem related_castBoundary {a' b' : List (SignedColor C)} (d : Slices D a b) (ha : a = a') (hb : b = b') :
    Related (d.castBoundary ha hb).readWord d.readWord := by subst a' b'; exact .refl _

/-- Place a fixed list of ordinary strands on both sides of every transported feature. -/
theorem exists_padded (L R : List (SignedColor C)) (m : Event G → Event H)
    (strip : ∀ S : HorizontalSlice D, ∃ M : HorizontalSlice P, M.feature.event = m S.feature.event ∧
      M.feature.read = S.feature.read ∧ M.leftContext.colors = L ++ S.leftContext.colors ∧
      M.rightContext.colors = S.rightContext.colors ++ R) (d : Slices D a b) :
    ∃ n : Slices P ((L++a)++R) ((L++b)++R), n.events = d.events.map m ∧
      WordEquiv false n.readWord (((RibbonWord.id L).tensor d.readWord).tensor (.id R)) := by
  induction d with
  | vertical a =>
    exact ⟨.vertical _,rfl,((WordEquiv.tensor (.tensorId L a) (.refl (RibbonWord.id R))).trans (.tensorId (L++a) R)).symm⟩
  | step S rest ih =>
    obtain ⟨M,hm,hf,hl,hr⟩ := strip S
    obtain ⟨n,he,hw⟩ := ih
    have eq (b : List (SignedColor C)) : ((L++((S.leftContext.colors++b)++S.rightContext.colors))++R) =
        ((L++S.leftContext.colors)++b)++(S.rightContext.colors++R) := by simp only [List.append_assoc]
    let tail := n.castBoundary (eq S.feature.read.2.1) rfl
    obtain ⟨k,ke,kw⟩ := exists_step_read M _ _ S.feature.read.2.2 hl hr hf tail
    have eqWord {x y} {f g : RibbonWord (C := C) x y} (h : f = g) : WordEquiv false f g := by subst g; exact .refl _
    exact ⟨k.castBoundary (eq S.feature.read.1).symm rfl,
      (events_castBoundary ..).trans (ke.trans (congrArg₂ List.cons hm ((events_castBoundary ..).trans he))),
      Related.equiv ((related_castBoundary ..).trans ((Related.mk (eqWord kw)).trans
        (((SlicedDiagram.pad_step L R _ _ S.feature.read.2.2).comp ((related_castBoundary n (eq S.feature.read.2.1) rfl).trans (.mk hw))).trans
          ((right_comp _ _ R).trans ((left_comp L _ _).tensor (.refl _))))))⟩

end

end Turaev94.RibbonGraphs.StandardProjection.Slices
