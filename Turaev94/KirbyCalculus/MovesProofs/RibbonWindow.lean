/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MeridianBlock
public import Turaev94.RibbonGraphs.RealizationProofs.WordRealize
import Turaev94.RibbonGraphs.CategoryLaws.VerticalDescent
import Turaev94.RibbonGraphs.CategoryLaws.ClassTensor

/-!
# Closing a local ribbon replacement in a geometric exterior

The same four exterior surfaces can close several local tangles. Their
sliced representatives may have different heights and charts. Stacking
and juxtaposition descend through these choices before reading the word.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {s t u v : List (SignedColor C)}

private theorem realizes_tensor_of_classes {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {f : RibbonWord s t} {g : RibbonWord u v} (hf : f.Realizes G.isotopyClass) (hg : g.Realizes H.isotopyClass) :
    (f.tensor g).Realizes (G.juxtapose H).isotopyClass := by
  obtain ⟨G',D,d,eqG,wd⟩ := hf
  obtain ⟨H',E,e,eqH,we⟩ := hg
  change G'.isotopyClass = _ at eqG
  change H'.isotopyClass = _ at eqH
  rw [(G.isJuxtaposition_juxtapose H).isotopyClass_eq_juxtapose,← eqG,← eqH,
    ← (G'.isJuxtaposition_juxtapose H').isotopyClass_eq_juxtapose]
  exact (G'.isJuxtaposition_juxtapose H').realizes_tensor_of_slicings d e wd we

private theorem realizes_comp_of_classes {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C t u}
    {K : ColoredRibbonSurface C s u} (S : StackedRepresentative G H K)
    {f : RibbonWord s t} {g : RibbonWord t u} (hf : f.Realizes G.isotopyClass) (hg : g.Realizes H.isotopyClass) :
    (f.comp g).Realizes K.isotopyClass := by
  obtain ⟨G',D,d,eqG,wd⟩ := hf
  obtain ⟨H',E,e,eqH,we⟩ := hg
  obtain ⟨K',R,k,⟨T⟩,wk⟩ := d.exists_sliced_stack e
  exact ⟨K',R,k,(T.ambientIsotopic_of_ambientIsotopic S (Quotient.exact eqG) (Quotient.exact eqH)).isotopyClass_eq,
    wk.allow_coupons.trans (.comp wd we)⟩

/-- A closed diagram obtained by putting a tangle between two lateral
surfaces, then stacking the layers above and below the result. -/
def ClosesInExterior {l l' r r' : List (SignedColor C)}
    (left : ColoredRibbonSurface C l l') (right : ColoredRibbonSurface C r r')
    (below : ColoredRibbonSurface C [] ((l++s)++r)) (above : ColoredRibbonSurface C ((l'++t)++r') [])
    (box : ColoredRibbonSurface C s t) (whole : ColoredRibbonSurface C [] []) : Prop :=
  ∃ upper closed,
    Nonempty (StackedRepresentative ((left.juxtapose box).juxtapose right) above upper) ∧
    Nonempty (StackedRepresentative below upper closed) ∧ closed.isotopyClass = whole.isotopyClass

/-- Closing realized local and exterior pieces gives the corresponding
closed word on the actual isotopy class of the whole diagram. -/
theorem ClosesInExterior.realizes_withExterior {l l' r r' : List (SignedColor C)}
    {L : ColoredRibbonSurface C l l'} {R : ColoredRibbonSurface C r r'}
    {B : ColoredRibbonSurface C [] ((l++s)++r)} {A : ColoredRibbonSurface C ((l'++t)++r') []}
    {X : ColoredRibbonSurface C s t} {G : ColoredRibbonSurface C [] []} (exterior : ClosesInExterior L R B A X G)
    {left : RibbonWord l l'} {right : RibbonWord r r'} {below : RibbonWord [] ((l++s)++r)}
    {above : RibbonWord ((l'++t)++r') []} {box : RibbonWord s t}
    (hl : left.Realizes L.isotopyClass) (hr : right.Realizes R.isotopyClass)
    (hb : below.Realizes B.isotopyClass) (ha : above.Realizes A.isotopyClass) (hx : box.Realizes X.isotopyClass) :
    (box.withExterior left right below above).Realizes G.isotopyClass := by
  obtain ⟨_,_,⟨upper⟩,⟨closed⟩,eq⟩ := exterior
  rw [← eq]
  exact realizes_comp_of_classes closed hb (realizes_comp_of_classes upper
    (realizes_tensor_of_classes (realizes_tensor_of_classes hl hx) hr) ha)

end Turaev94.RibbonGraphs
