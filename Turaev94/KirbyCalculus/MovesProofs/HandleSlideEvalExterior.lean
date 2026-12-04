/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionNeighborhoods
import all Turaev94.KirbyCalculus.InvarianceProofs.ProjectionNeighborhoods
import Turaev94.KirbyCalculus.MovesProofs.HandleSlideForm

/-!
# Common framed strips for the two drawings of a handle slide

Pull each aligned ribbon back from its drawing and straighten it at the
absolute framing of its core. The widths can be chosen simultaneously for
the two links. Every unchanged component then has the same parametrized
strip on both sides, including the stationary component.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

/-- A component with unchanged curve and framing has exactly the same strip
in the common spatial coordinates of the slide. -/
theorem HandleSlide.ribbonStrip_eq_of_ne_moving (h : HandleSlide P Q) {i : Fin m}
    (hi : i ≠ h.moving) :
    Q.link.ribbonStrip (h.components i)
      (Q.link.framing (h.components i) - Q.link.writhe (h.components i)) =
    P.link.ribbonStrip i (P.link.framing i - P.link.writhe i) := by
  have curve := h.curves_eq i hi
  have writhe : Q.link.writhe (h.components i) = P.link.writhe i :=
    FramedLinkDiagram.overcrossingSum_eq_of_curves_eq curve curve
  have plane : Q.link.plane (h.components i) = P.link.plane i := funext fun t ↦
    Complex.ext (congrArg Prod.fst (curve t)) (congrArg (fun x : Space ↦ x.2.2) (curve t))
  funext u
  simp only [LinkProjection.ribbonStrip, LinkProjection.ribbonDirection, curve, plane,
    h.other_framings i hi, writhe]

/-- Straighten both complete families of drawings with the same positive
widths. The motion on each side takes its transported old graph back to the
original graph. The widths work for every thinner choice and every color. -/
theorem HandleSlide.exists_common_framed_strips (h : HandleSlide P Q)
    {J : Type*} [Nonempty J] [Fintype J] {c d : J → Fin m → C}
    (p : (j : J) → ColoredSurgeryProjection P (c j))
    (q : (j : J) → ColoredSurgeryProjection Q (d j)) :
    ∃ δ : Fin m → ℝ, (∀ i, 0 < δ i) ∧ ∀ ε : Fin m → ℝ, (∀ i, 0 < ε i ∧ ε i ≤ δ i) →
      ∀ j, ∃ U V : SpaceIsotopy,
        (∀ x ∈ P.graph.surface.support,
          U.forward (1,(p j).ambient.forward (1,x)) = x ∧
          V.forward (1,(q j).ambient.forward (1,x)) = x) ∧
        (∀ i u, u ∈ unitSquare → U.forward (1,((p j).alignedAnnulus i).param u) =
          P.link.ribbonStrip i (P.link.framing i - P.link.writhe i) (u.1,ε i * (u.2-1/2))) ∧
        (∀ i u, u ∈ unitSquare → V.forward (1,((q j).alignedAnnulus (h.components i)).param u) =
          Q.link.ribbonStrip (h.components i) (Q.link.framing (h.components i) -
            Q.link.writhe (h.components i)) (u.1,ε i * (u.2-1/2))) ∧
        ∀ i, i ≠ h.moving → ∀ u ∈ unitSquare,
          U.forward (1,((p j).alignedAnnulus i).param u) =
            V.forward (1,((q j).alignedAnnulus (h.components i)).param u) := by
  classical
  choose a ha before using fun j ↦ (p j).exists_uniform_straightening
  choose b hb after using fun j ↦ (q j).exists_uniform_straightening
  let bound (i : Fin m) (j : J) := min (a j i) (b j (h.components i))
  let δ (i : Fin m) := Finset.univ.inf' Finset.univ_nonempty (bound i)
  have le (i : Fin m) (j : J) : δ i ≤ bound i j :=
    Finset.inf'_le _ (Finset.mem_univ j)
  refine ⟨δ,fun i ↦ (Finset.lt_inf'_iff ..).mpr (fun j _ ↦ lt_min (ha j i) (hb j _)),?_⟩
  intro ε size j
  obtain ⟨U,fixU,actU⟩ := before j ε fun i ↦
    ⟨(size i).1,(size i).2.trans ((le i j).trans (min_le_left ..))⟩
  obtain ⟨V,fixV,actV⟩ := after j (ε ∘ h.components.symm) (by
    intro k
    obtain ⟨i,rfl⟩ := h.components.surjective k
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      And.intro (size i).1 ((size i).2.trans ((le i j).trans (min_le_right ..))))
  let U' := (p j).ambient.symm.trans U
  let V' := (q j).ambient.symm.trans V
  have left (i u) (hu : u ∈ unitSquare) :
      U'.forward (1,((p j).alignedAnnulus i).param u) = _ := actU i u hu
  have right (i u) (hu : u ∈ unitSquare) :
      V'.forward (1,((q j).alignedAnnulus (h.components i)).param u) =
        Q.link.ribbonStrip (h.components i) (Q.link.framing (h.components i) -
          Q.link.writhe (h.components i)) (u.1,ε i * (u.2-1/2)) := by
    change V.forward (1,((q j).pulledBackAnnulus (h.components i)).param u) = _
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using actV (h.components i) u hu
  refine ⟨U',V',?_,left,right,?_⟩
  · intro x hx
    have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    change U.forward (1,(p j).ambient.backward (1,(p j).ambient.forward (1,x))) = x ∧
      V.forward (1,(q j).ambient.backward (1,(q j).ambient.forward (1,x))) = x
    rw [(p j).ambient.left_inv 1 ht,(q j).ambient.left_inv 1 ht]
    exact ⟨fixU x hx,fixV x (h.graph_eq ▸ hx)⟩
  · intro i hi u hu
    rw [left i u hu,right i u hu,h.ribbonStrip_eq_of_ne_moving hi]

end Turaev94.KirbyCalculus
