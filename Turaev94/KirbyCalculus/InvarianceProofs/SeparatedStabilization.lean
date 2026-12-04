/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.Descent
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Turaev94.KirbyCalculus.InvarianceProofs.SeparatedDiskPosition
import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionTransport
import Turaev94.KirbyCalculus.InvarianceProofs.SeparatedSignature
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Independence of the separated disk in a stabilization witness

For an arbitrary surgery pair, every drawing after inserting a circle in
one separated disk also draws the insertion in any other separated disk.
The transported family has the same normalized sum for either sign.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SurgeryPair.SeparatedDisk

open CategoryTheory RibbonGraphs Set TauCeti ColoredSurgeryProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m}

private theorem exists_transport (disk target : P.SeparatedDisk) (s : KirbySign) :
    ∃ (J : SpaceIsotopy),
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) P.graph P.graph) ∧
      ∀ i t, (P.insertKirbyCircle target s).link.curve i t =
        J.forward (1,(P.insertKirbyCircle disk s).link.curve i t) := by
  obtain ⟨J,fixed,circle⟩ := disk.exists_isotopy_between_disks target s
  have onGraph {p} (hp : p ∈ P.graph.surface.support) : p = J.forward (1,p) :=
    (fixed 1 p (.inr hp)).symm
  refine ⟨J,⟨{
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_patch := fun b u hu ↦ onGraph (P.graph.surface.band_subset b ⟨u,hu,rfl⟩)
    band_direction := fun _ ↦ rfl
    band_color := fun _ ↦ rfl
    annulus_patch := fun a u hu ↦ onGraph (P.graph.surface.annulus_subset a ⟨u,hu,rfl⟩)
    annulus_direction := fun _ ↦ rfl
    annulus_color := fun _ ↦ rfl
    coupon_patch := fun q u hu ↦ onGraph (P.graph.surface.coupon_subset q ⟨u,hu,rfl⟩)
    coupon_boundary := fun _ _ ↦ rfl
    coupon_color := fun _ ↦ HEq.rfl }⟩,?_⟩
  intro i t
  cases i using Fin.cases with
  | zero => exact (circle t).symm
  | succ i => exact (fixed 1 _ (.inl (P.link.range_curve_subset_range_lifted i ⟨t,rfl⟩))).symm

/-- Transfer the whole sliced drawing of a stabilization between separated disks. -/
theorem exists_projection_with_same_word (disk target : P.SeparatedDisk) (s : KirbySign)
    {color : Fin (m+1) → C} (q : ColoredSurgeryProjection (P.insertKirbyCircle target s) color) :
    ∃ p : ColoredSurgeryProjection (P.insertKirbyCircle disk s) color,
      p.whole = q.whole ∧ p.sliced.readWord = q.sliced.readWord := by
  obtain ⟨J,⟨graph⟩,curve⟩ := disk.exists_transport target s
  exact ⟨q.ofSpaceIsotopy (P := P.insertKirbyCircle disk s) (Q := P.insertKirbyCircle target s) J graph curve (fun _ ↦ rfl),rfl,rfl⟩

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I]

/-- Any normalized value attained by an insertion in one separated disk is attained
in every separated disk of the same pair, with the same framing sign. -/
theorem range_normalizedKirbySum_insertKirbyCircle_eq (disk target : P.SeparatedDisk) (s : KirbySign)
    (F : TuraevColors K C I) (D Δ : Kˣ) :
    range (normalizedKirbySum F D Δ (P := P.insertKirbyCircle disk s)) =
      range (normalizedKirbySum F D Δ (P := P.insertKirbyCircle target s)) := by
  suffices sub : ∀ B A : P.SeparatedDisk,
      range (normalizedKirbySum F D Δ (P := P.insertKirbyCircle A s)) ⊆
        range (normalizedKirbySum F D Δ (P := P.insertKirbyCircle B s)) from
    Subset.antisymm (sub target disk) (sub disk target)
  rintro B A _ ⟨q,rfl⟩
  obtain ⟨J,⟨graph⟩,curve⟩ := B.exists_transport A s
  refine ⟨fun c ↦ (q c).ofSpaceIsotopy (P := P.insertKirbyCircle B s) (Q := P.insertKirbyCircle A s)
    J graph curve (fun _ ↦ rfl),?_⟩
  simp only [normalizedKirbySum,SurgeryPair.insertKirbyCircle,
    FramedLinkDiagram.signature_insertKirbyCircle]
  rfl

end Turaev94.KirbyCalculus.SurgeryPair.SeparatedDisk
