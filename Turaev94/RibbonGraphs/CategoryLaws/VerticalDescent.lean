/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.StackTransport
import Turaev94.RibbonGraphs.CategoryLaws.DirectedSlot
import Turaev94.RibbonGraphs.CategoryLaws.FlatMatching
import Turaev94.RibbonGraphs.CategoryLaws.SeamIsotopy
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Vertical composition descends through decorated ambient isotopy

Flat boundary coordinates give independently extendible motions on the
two halves. A closed joined component has a free starting port for every
one of its bands. Its designated annulus boundary is the union of the
transported designated sides of these bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t : List (SignedColor C)}
    {G G' : ColoredRibbonSurface C r s} {H H' : ColoredRibbonSurface C s t}
    {L L' : ColoredRibbonSurface C r t}

private theorem closed_boundary {I J F : AmbientIsotopy} (m : ColoredMatching I G G') (n : ColoredMatching J H H')
    (lo : F.OnHalf I 0) (hi : F.OnHalf J (1/2)) (A : JoinedBand G.surface H.surface) (closed : A.IsClosed _ _) :
    F.endpoint '' joinedSide G H A = joinedSide G' H' ((m.joinedBandEquiv n) A) := by
  let P (b : StackBand G.surface H.surface) := compressHeight (stackBandData G H b).1 '' (stackBandData G H b).2.1.directedSide
  let Q (b : StackBand G'.surface H'.surface) := compressHeight (stackBandData G' H' b).1 '' (stackBandData G' H' b).2.1.directedSide
  let g := m.bands.sumCongr n.bands
  have piece (b : StackBand G.surface H.surface) (hb : joinedComponent _ _ b = A) :
      F.endpoint '' P b = Q (g b) := by
    cases b with
    | inl b =>
      obtain ⟨i,he⟩ := closed (.inl b) hb (G.surface.band b).start
      have port : G.surface.freeEnd .top i = (b,(G.surface.band b).start) := G.surface.ends.symm_apply_eq.mpr he.symm
      exact (lo.image (fun _ hx ↦ G.surface.in_slab _ (G.surface.band_subset b ((G.surface.band b).directedSide_subset_support hx)))).trans
        (congrArg (compressHeight 0 '' ·) (m.image_directedSide_of_free_start .top i b port))
    | inr b =>
      obtain ⟨i,he⟩ := closed (.inr b) hb (H.surface.band b).start
      have port : H.surface.freeEnd .bottom i = (b,(H.surface.band b).start) := H.surface.ends.symm_apply_eq.mpr he.symm
      exact (hi.image (fun _ hx ↦ H.surface.in_slab _ (H.surface.band_subset b ((H.surface.band b).directedSide_subset_support hx)))).trans
        (congrArg (compressHeight (1/2) '' ·) (n.image_directedSide_of_free_start .bottom i b port))
  change F.endpoint '' (⋃ b : {b // joinedComponent _ _ b = A}, P b.val) =
    ⋃ b : {b // joinedComponent _ _ b = (m.joinedBandEquiv n) A}, Q b.val
  rw [image_iUnion]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨b,hb⟩,hx⟩
    exact ⟨⟨g b,congrArg (m.joinedBandEquiv n) hb⟩,(piece b hb) ▸ hx⟩
  · rintro ⟨⟨b,hb⟩,hx⟩
    obtain ⟨b,rfl⟩ := g.surjective b
    have h := (m.joinedBandEquiv n).injective (a₁ := joinedComponent _ _ b) hb
    exact ⟨⟨b,h⟩,(piece b h).symm ▸ hx⟩

/-- Arbitrary stacked representatives of ambiently isotopic inputs are ambiently isotopic. -/
theorem StackedRepresentative.ambientIsotopic_of_ambientIsotopic
    (P : StackedRepresentative G H L) (Q : StackedRepresentative G' H' L')
    (hg : AmbientIsotopic G G') (hh : AmbientIsotopic H H') : AmbientIsotopic L L' := by
  obtain ⟨I,left,⟨m⟩⟩ := hg.exists_flat_matching .top
  obtain ⟨J,right,⟨n⟩⟩ := hh.exists_flat_matching .bottom
  obtain ⟨F,halves⟩ := exists_isotopy_of_exterior (I := I) (J := J)
    (fun t p hp ↦ left t p (sub_nonpos.mpr hp)) (fun t p hp ↦ right t p hp)
  have lo : F.OnHalf I 0 := fun p hp ↦ (halves p hp).1
  have hi : F.OnHalf J (1/2) := fun p hp ↦ (halves p hp).2
  exact P.ambientIsotopic_of_half_maps m n lo hi Q (fun A ↦ closed_boundary m n lo hi A.val A.property)

/-- On coupon-free representatives, equality of the input tangle classes gives equality of the stacked tangle classes. -/
theorem StackedRepresentative.tangleClass_eq_of_input_classes
    {A A' : ColoredRibbonTangle C r s} {B B' : ColoredRibbonTangle C s t} {X Y : ColoredRibbonTangle C r t}
    (P : StackedRepresentative A.val B.val X.val) (Q : StackedRepresentative A'.val B'.val Y.val)
    (ha : (Quotient.mk _ A : RibbonTangleHom C r s) = Quotient.mk _ A')
    (hb : (Quotient.mk _ B : RibbonTangleHom C s t) = Quotient.mk _ B') :
    (Quotient.mk _ X : RibbonTangleHom C r t) = Quotient.mk _ Y :=
  Quotient.sound (P.ambientIsotopic_of_ambientIsotopic Q (Quotient.exact ha) (Quotient.exact hb))

end Turaev94.RibbonGraphs

