/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackReading
public import Turaev94.RibbonGraphs.RealizationProofs.Assembly

/-!
# Realization of vertical composition by a sliced geometric stack
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    {D : StandardProjection G} {E : StandardProjection H}

/-- Stack two complete slicings, retaining the actual joined components and their colors.
The equivalence of the read words uses only relations valid for tangles. -/
theorem StandardProjection.SlicedProjection.exists_sliced_stack (d : SlicedProjection D) (e : SlicedProjection E) :
    ∃ (K : ColoredRibbonSurface C r t) (P : StandardProjection K) (n : SlicedProjection P),
      Nonempty (StackedRepresentative G H K) ∧ WordEquiv false n.readWord (d.readWord.comp e.readWord) := by
  obtain ⟨m,K,S,L,U,_,lo,hi,cores⟩ := exists_stack_halves d e
  obtain ⟨P,lf,uf⟩ := exists_stack_projection S L U lo hi cores
  have ev := stack_event_cases S L U lo hi cores d.generic e.generic
  have gen := stack_generic L U cores d.generic e.generic lf uf ev
  obtain ⟨n,hn⟩ := exists_comp_slicing P d e gen L.event U.event
    (L.exists_strip_transport d.generic lf) (U.exists_strip_transport e.generic uf)
    (fun a _ ↦ by simpa only [zero_add] using L.levels lf a) (fun b _ ↦ U.levels uf b) ev
  exact ⟨K,P,n,⟨S⟩,hn⟩

/-- Every geometric representative of a stack realizes the composite of its input words. -/
theorem StackedRepresentative.realizes_comp_of_slicings {K : ColoredRibbonSurface C r t}
    (S : StackedRepresentative G H K) (d : SlicedProjection D) (e : SlicedProjection E)
    {f : RibbonWord r s} {g : RibbonWord s t} (hf : WordEquiv true d.readWord f) (hg : WordEquiv true e.readWord g) :
    (f.comp g).Realizes K.isotopyClass := by
  obtain ⟨J,P,n,⟨T⟩,hn⟩ := d.exists_sliced_stack e
  exact ⟨J,P,n,T.isotopyClass_eq S,hn.allow_coupons.trans (.comp hf hg)⟩

/-- Geometric soundness identifies all realizations of this composite with the stack class. -/
theorem StackedRepresentative.realizes_comp_iff_of_slicings {K : ColoredRibbonSurface C r t}
    (S : StackedRepresentative G H K) (d : SlicedProjection D) (e : SlicedProjection E)
    {f : RibbonWord r s} {g : RibbonWord s t} (hf : WordEquiv true d.readWord f) (hg : WordEquiv true e.readWord g)
    (k : RibbonGraphHom C r t)
    (sound : ∀ {A B : ColoredRibbonSurface C r t} {P : StandardProjection A} {Q : StandardProjection B}
      (p : SlicedProjection P) (q : SlicedProjection Q), WordEquiv true p.readWord q.readWord → p.realization = q.realization) :
    (f.comp g).Realizes k ↔ ∃ J, Nonempty (StackedRepresentative G H J) ∧ J.isotopyClass = k :=
  S.realizes_comp_iff (S.realizes_comp_of_slicings d e hf hg) k sound

end Turaev94.RibbonGraphs
