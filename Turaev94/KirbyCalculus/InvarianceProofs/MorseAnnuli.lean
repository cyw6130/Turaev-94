/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.MorsePosition
public import Turaev94.KirbyCalculus.InvarianceProofs.AnnularDrawing
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Turaev94.KirbyCalculus.InvarianceProofs.AdjoinFramedAnnuli
import Turaev94.KirbyCalculus.Presentations

/-!
# Blackboard surgery annuli prepared in the complement of the retained graph

The numbered annuli have one standard projection for the entire link. Their
parametrized cores follow the same ambient motion as the old colored graph.
The measured framing in every subsequent slicing that retains these cores is
the input writhe. The outstanding integral curl count is the difference
between the prescribed framing and this writhe.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SurgeryPair

open CategoryTheory RibbonGraphs StandardProjection Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ}

private theorem exists_annuli_in_slab (Q : SurgeryPair C m)
    (inside : ∀ p ∈ range Q.link.lifted, p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ A : Fin m → Annulus, Pairwise (fun i j ↦ Disjoint (A i).support (A j).support) ∧
      ∀ i, Disjoint (A i).support Q.graph.surface.support ∧
        (∀ p ∈ (A i).support, p.2.2 ∈ Ioo (0 : ℝ) 1) ∧ (A i).IsBlackboard ∧
        (A i).increasing = true ∧ ∀ t, (A i).param (t,1/2) = Q.link.curve i (2 * Real.pi * t) := by
  obtain ⟨U,hu,disj⟩ := Q.exists_disjoint_component_neighborhoods
  let V := {p : Space | p.2.2 ∈ Ioo (0 : ℝ) 1}
  have openV : IsOpen V := isOpen_Ioo.preimage continuous_snd.snd
  have core (i) : range (Q.link.curve i) ⊆ U i ∩ V :=
    subset_inter (hu i).2.1 (fun p hp ↦ inside p (Q.link.range_curve_subset_range_lifted i hp))
  choose A ε _ dir sub chart _ bb using fun i ↦ Q.link.exists_annulus i 0 (U i ∩ V)
    ((hu i).1.inter openV) (core i)
  have old (i) : (A i).support ⊆ U i := (sub i).trans inter_subset_left
  refine ⟨A,fun i j h ↦ (disj h).mono (old i) (old j),fun i ↦ ⟨(hu i).2.2.mono_left (old i),
    fun _ hp ↦ (sub i hp).2,bb i rfl,dir i,fun t ↦ ?_⟩⟩
  rw [chart]
  simp only [sub_self,mul_zero,LinkProjection.ribbonStrip,zero_smul,add_zero]

private theorem exists_annuli_drawing (A : Fin m → Annulus) (Q : SurgeryPair C m) (color : Fin m → C)
    (sep : Pairwise fun i j ↦ Disjoint (A i).support (A j).support)
    (inside : ∀ i p, p ∈ (A i).support → p.2.2 ∈ Ioo (0 : ℝ) 1)
    (bb : ∀ i, (A i).IsBlackboard)
    (core : ∀ i t, (A i).param (t,1/2) = Q.link.curve i (2 * Real.pi * t)) :
    ∃ (G : ColoredRibbonSurface C [] []) (_ : StandardProjection G) (labels : Fin m ≃ Fin G.surface.annuli),
      G.surface.bands = 0 ∧ G.surface.coupons = 0 ∧ ∀ i,
        G.surface.annulus (labels i) = A i ∧ G.annulusColor (labels i) = color i := by
  let E := (sphere C).graph
  have empty (p : Space) (h : p ∈ E.surface.support) : False := by
    obtain ⟨⟨i,_⟩,_⟩ := (mem_verticalPieces _ p).mp h
    exact i.elim0
  obtain ⟨G,parts,charts⟩ := AdjoinedAnnuli.exists_union E A color sep
    (fun _ ↦ disjoint_left.mpr fun _ _ h ↦ empty _ h) inside
  let : IsEmpty (Fin G.surface.bands) := ⟨fun i ↦ (parts.bands.symm i).elim0⟩
  let : IsEmpty (Fin G.surface.coupons) := ⟨fun i ↦ (parts.coupons.symm i).elim0⟩
  let labels : Fin m ≃ Fin G.surface.annuli := (Equiv.emptySum (Fin 0) (Fin m)).symm.trans parts.annuli
  have ann (i) : G.surface.annulus (labels i) = A i := (charts i).1
  let drawing := Q.link.annuliProjection G labels (fun j ↦ by
    obtain ⟨i,rfl⟩ := labels.surjective j
    exact ann i ▸ bb i) (fun i t ↦ ann i ▸ core i t)
  exact ⟨G,drawing,labels,by simpa only [Fintype.card_fin] using Fintype.card_eq_zero (α := Fin G.surface.bands),
    by simpa only [Fintype.card_fin] using Fintype.card_eq_zero (α := Fin G.surface.coupons),charts⟩

/-- Prepare a diagram of all surgery annuli next to the transported graph. A complete
slicing of any union with the displayed annuli measures their original self-writhes. -/
theorem exists_morse_blackboard_annuli (P : SurgeryPair C m) (color : Fin m → C) :
    ∃ (J : SpaceIsotopy) (R G H : ColoredRibbonSurface C [] []) (_ : StandardProjection G)
      (labels : Fin m ≃ Fin G.surface.annuli) (parts : AdjoinedAnnuli R H m),
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) P.graph R) ∧
      G.surface.bands = 0 ∧ G.surface.coupons = 0 ∧
      ∀ i, let a := labels i
        let b := parts.annuli (.inr i)
        H.surface.annulus b = G.surface.annulus a ∧ H.annulusColor b = color i ∧
        G.annulusColor a = color i ∧
        (∀ θ, directedCircle (G.surface.annulus a) θ = J.forward (1,P.link.curve i θ)) ∧
        (∀ t, let h := fun θ ↦ (directedCircle (G.surface.annulus a) θ).2.2
          deriv h t = 0 → deriv (deriv h) t ≠ 0) ∧
        ∀ {T : ColoredRibbonSurface C [] []} {D : StandardProjection T}
          (d : D.SlicedProjection) (c : Fin T.surface.annuli),
          EqOn (T.surface.coreCurve (.inr c)) (G.surface.coreCurve (.inr a)) (Icc 0 1) →
            annulusWrithe d c = P.link.writhe i := by
  obtain ⟨s,k,hk,Q,_,link,tr,inside,morse⟩ := P.exists_morse_pair_in_middle_slab zero_lt_one
  let J := SpaceIsotopy.verticalAffine hk (1/2) s
  obtain ⟨A,sep,data⟩ := exists_annuli_in_slab Q fun p hp ↦ by
    obtain ⟨lo,hi⟩ := inside p (.inl hp)
    exact ⟨by linarith,by linarith⟩
  obtain ⟨G,D,labels,bands,coupons,ga⟩ := exists_annuli_drawing A Q color sep
    (fun i ↦ (data i).2.1) (fun i ↦ (data i).2.2.1) (fun i ↦ (data i).2.2.2.2)
  obtain ⟨H,parts,ha⟩ := AdjoinedAnnuli.exists_union Q.graph A color sep
    (fun i ↦ (data i).1) (fun i ↦ (data i).2.1)
  refine ⟨J,Q.graph,G,H,D,labels,parts,tr,bands,coupons,fun i ↦ ?_⟩
  obtain ⟨_,_,_,inc,core⟩ := data i
  have directed (θ : ℝ) : directedCircle (G.surface.annulus (labels i)) θ = Q.link.curve i θ := by
    simp only [(ga i).1,directedCircle,inc,↓reduceIte,core]
    congr 1
    field_simp
  refine ⟨(ha i).1.trans (ga i).1.symm,(ha i).2,(ga i).2,fun θ ↦ (directed θ).trans ?_,?_,?_⟩
  · rw [link]
    exact P.link.curve_rescaleHeight hk (1/2) s i θ
  · simpa only [directed] using morse i
  · intro T E d c same
    have model : ∀ t, (G.surface.annulus (labels i)).param (t,1/2) =
        Q.link.curve i (2 * Real.pi * t) := fun t ↦ (ga i).1 ▸ core t
    have allCore (t : ℝ) : (T.surface.annulus c).param (t,1/2) = Q.link.curve i (2 * Real.pi * t) :=
      ((T.surface.annulus c).core_param_eq_of_eqOn _ same t).trans (model t)
    rw [annulusWrithe_eq_writhe_of_core c Q.link i allCore d,link,
      FramedLinkDiagram.writhe_rescaleHeight]

end Turaev94.KirbyCalculus.SurgeryPair
