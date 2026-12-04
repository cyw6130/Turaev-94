/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionTransport
public import Turaev94.KirbyCalculus.InvarianceProofs.Relabeling

/-!
# Transporting a surgery drawing along labeled ambient motion

The original annulus labels, angular parameters, and colored charts may all
move together. Reindexing the coloring sum recovers exactly the scalar of
the given family at the endpoint.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory RibbonGraphs TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} (J : SpaceIsotopy) (labels : Fin m ≃ Fin m)
  (r : Fin m → AngularReparametrization)
  (graph : ColoredReplacement (fun x y ↦ y = J.forward (1,x)) P.graph Q.graph)
  (curves : ∀ i t, Q.link.curve (labels i) ((r i).angle t) = J.forward (1,P.link.curve i t))
  (framings : ∀ i, Q.link.framing (labels i) = P.link.framing i)

/-- Pull back a colored projection along a chartwise ambient motion with
possibly permuted labels and new angular parameters. -/
def ofLabeledSpaceIsotopy {b : Fin m → C} (q : ColoredSurgeryProjection Q b) :
    ColoredSurgeryProjection P (b ∘ labels) where
  whole := q.whole
  drawing := q.drawing
  sliced := q.sliced
  ambient := J.trans q.ambient
  image := q.image
  transport := graph.compMap q.transport
  retained := q.retained
  match_retained := q.match_retained
  pieces := q.pieces.relabel labels
  reparam i := (q.reparam (labels i)).comp (r i)
  matches_core i t := (q.matches_core (labels i) ((r i).angle t)).trans
    (congrArg (fun x ↦ q.ambient.forward (1,x)) (curves i t))
  matches_framing i := (q.matches_framing (labels i)).trans (framings i)
  matches_color i := q.matches_color (labels i)

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I]
  (F : TuraevColors K C I)

include J labels r graph curves framings in
/-- For an arbitrary endpoint drawing family, a chartwise ambient motion
preserving oriented framed cores yields a source family with the same sum. -/
theorem exists_kirbySum_eq_of_labeledSpaceIsotopy
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    ∃ p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c), kirbySum F p = kirbySum F q := by
  classical
  let e := labels.arrowCongr (Equiv.refl I)
  have draw (c : Fin m → I) : ∃ p : ColoredSurgeryProjection P (F.obj ∘ c),
      p.value F = (q (e c)).value F := by
    have b : ((F.obj ∘ e c) ∘ labels) = F.obj ∘ c := funext fun i ↦
      congrArg (F.obj ∘ c) (labels.symm_apply_apply i)
    let p := ofLabeledSpaceIsotopy J labels r graph curves framings (q (e c))
    have transport {b d : Fin m → C} (z : ColoredSurgeryProjection P b) (h : b = d) :
        (h ▸ z : ColoredSurgeryProjection P d).value F = z.value F := by cases h; rfl
    exact ⟨b ▸ p,transport p b⟩
  choose p hp using draw
  refine ⟨p,Fintype.sum_equiv e _ _ (fun c ↦ ?_)⟩
  rw [hp,← labels.prod_comp (fun i ↦ F.colorDim (e c i))]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ congrArg (F.colorDim ∘ c) (labels.symm_apply_apply i).symm

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
