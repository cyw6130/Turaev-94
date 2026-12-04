/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.Stabilization
import Turaev94.KirbyCalculus.MovesProofs.FennRourkeSignature
import Turaev94.KirbyCalculus.MovesProofs.HandleSlideForm
import Turaev94.KirbyCalculus.MovesProofs.LabeledMotion
import Turaev94.KirbyCalculus.MovesProofs.MeridianDisk
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Fenn–Rourke insertion in an empty window with a separated meridian disk

The meridian may be tilted, have arbitrary axes, and carry any component
label. A simultaneous ambient motion gives the comparison drawing. Its mixed
linking numbers vanish because its projected ellipse lies in the empty disk.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set TauCeti

private theorem eq_of_periodic_ico {α : Type*} {f g : ℝ → α}
    (hf : Function.Periodic f (2*Real.pi)) (hg : Function.Periodic g (2*Real.pi))
    (eq : ∀ t : Ico (0:ℝ) (2*Real.pi), f t = g t) (t : ℝ) : f t = g t := by
  have h : Function.Periodic (fun s ↦ (f s,g s)) (2*Real.pi) := fun s ↦ Prod.ext (hf s) (hg s)
  obtain ⟨x,hx,he⟩ := h.exists_mem_Ico₀ Real.two_pi_pos t
  exact (congrArg Prod.fst he).trans ((eq ⟨x,hx⟩).trans (congrArg Prod.snd he).symm)

namespace FennRourkeInsertion

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)} (h : FennRourkeInsertion P Q)
  (empty : Disjoint (range P.link.lifted ∪ P.graph.surface.support) h.cylinder.window)
  (disk : P.SeparatedDisk)
  (inside : ∀ s, dist (⟨(h.cylinder.meridian s).1,(h.cylinder.meridian s).2.2⟩ : ℂ) disk.center ≤ disk.radius)

include empty in
private theorem curves_eq_of_empty (i : Fin m) (t : ℝ) :
    Q.link.curve (h.components i.succ) t = P.link.curve i t :=
  eq_of_periodic_ico (Q.link.periodic_curve (h.components i.succ)) (P.link.periodic_curve i) (fun u ↦
    (h.link_pieces (i,u)).2 (disjoint_left.mp empty (.inl ⟨(i,u),rfl⟩))) t

private theorem meridian_curve (t : ℝ) :
    Q.link.curve (h.components 0) t = h.cylinder.meridian t := by
  apply eq_of_periodic_ico (Q.link.periodic_curve _)
  · intro s
    simp only [TwistCylinder.meridian,periodic_circleMap _ _ s,Real.sin_add_two_pi]
  · exact h.meridian

include empty inside in
private theorem meridian_linking_zero (i : Fin m) :
    Q.link.linkingMatrix (h.components 0) (h.components i.succ) = 0 := by
  let pic (p : Space) : ℂ := ⟨p.1,p.2.2⟩
  have apart (t u : Ico (0:ℝ) (2*Real.pi)) : Q.link.plane (h.components 0) t ≠
      Q.link.plane (h.components i.succ) u := by
    intro he
    have hit : pic (h.cylinder.meridian t) = P.link.projected (i,u) :=
      ((congrArg pic (h.meridian t)).symm.trans he).trans (congrArg pic (h.curves_eq_of_empty empty i u))
    exact (disk.outside_link (i,u)).not_ge (hit ▸ inside t)
  rw [FramedLinkDiagram.linkingMatrix,ite_eq_right (h.components.injective.ne (Fin.succ_ne_zero i).symm),
    FramedLinkDiagram.overcrossingSum_eq_zero_of_projected_ne _ _ _ apart,
    FramedLinkDiagram.overcrossingSum_eq_zero_of_projected_ne _ _ _ (fun t u ↦ (apart u t).symm)]
  decide

include empty inside in
/-- The separated meridian shifts the signature by one for any component count. -/
theorem signature_eq_add_one_of_separatedDisk :
    Q.link.signature = P.link.signature + 1 := by
  apply h.signature_eq_add_one_of_mixed
  intro i j ne
  have a := h.curves_eq_of_empty empty i
  have b := h.curves_eq_of_empty empty j
  simp only [h.meridian_linking_zero empty disk inside,zero_mul,add_zero]
  simp only [FramedLinkDiagram.linkingMatrix,h.components.injective.eq_iff,Fin.succ_inj,
    ne,↓reduceIte,FramedLinkDiagram.overcrossingSum_eq_of_curves_eq a b,
    FramedLinkDiagram.overcrossingSum_eq_of_curves_eq b a]

variable {K I : Type*} [CommRing K] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
  [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
  (F : ModularCategory K C I)

include empty inside in
/-- The normalized sums of arbitrary drawings agree for an empty Fenn–Rourke
window whose projected meridian fits in a separated disk. -/
theorem normalizedKirbySum_eq_of_separatedDisk (rank : F.RankChoice) (D Δ : Kˣ)
    (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (same : ∀ n (A B : SurgeryPair C n), SameUnorientedPresentation A B →
      ∀ (a : (c : Fin n → I) → ColoredSurgeryProjection A (F.obj ∘ c))
        (b : (c : Fin n → I) → ColoredSurgeryProjection B (F.obj ∘ c)),
        ColoredSurgeryProjection.kirbySum F.toTuraevColors a = ColoredSurgeryProjection.kirbySum F.toTuraevColors b)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin (m+1) → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    ColoredSurgeryProjection.normalizedKirbySum F.toTuraevColors D Δ p =
      ColoredSurgeryProjection.normalizedKirbySum F.toTuraevColors D Δ q := by
  obtain ⟨J,fix,mer⟩ := disk.exists_isotopy_to_meridian h.cylinder inside
  let R := P.insertKirbyCircle disk .positive
  have piece {x y : Space} (rel : h.cylinder.replaces x y) (hx : x ∈ P.graph.surface.support) :
      y = J.forward (1,x) := (rel.2 (disjoint_left.mp empty (.inr hx))).trans (fix 1 x (.inr hx)).symm
  let g := h.graph_pieces
  let transport : ColoredReplacement (fun x y ↦ y = J.forward (1,x)) R.graph Q.graph :=
    { g with
      band_patch := fun b u hu ↦ piece (g.band_patch b u hu) (.inl (.inl (mem_iUnion.mpr ⟨b,u,hu,rfl⟩)))
      annulus_patch := fun a u hu ↦ piece (g.annulus_patch a u hu) (.inl (.inr (mem_iUnion.mpr ⟨a,u,hu,rfl⟩)))
      coupon_patch := fun z u hu ↦ piece (g.coupon_patch z u hu) (.inr (mem_iUnion.mpr ⟨z,u,hu,rfl⟩)) }
  let r : AngularReparametrization := ⟨id,contDiff_id,fun t ↦ by simp,fun _ ↦ rfl⟩
  have curves (i : Fin (m+1)) (t : ℝ) : Q.link.curve (h.components i) (r.angle t) = J.forward (1,R.link.curve i t) := by
    cases i using Fin.cases with
    | zero => exact (h.meridian_curve t).trans (mer t).symm
    | succ i =>
      exact (h.curves_eq_of_empty empty i t).trans
        (fix 1 _ (.inl (P.link.range_curve_subset_range_lifted i ⟨t,rfl⟩))).symm
  have frame (i : Fin (m+1)) : Q.link.framing (h.components i) = R.link.framing i := by
    cases i using Fin.cases with
    | zero => exact h.meridian_framing
    | succ i =>
      change Q.link.framing (h.components i.succ) = P.link.framing i
      simpa only [h.meridian_linking_zero empty disk inside,zero_pow (by decide : 2 ≠ 0),add_zero]
          using h.framings i
  obtain ⟨a,eq⟩ := ColoredSurgeryProjection.exists_kirbySum_eq_of_labeledSpaceIsotopy
    J h.components (fun _ ↦ r) transport curves frame F.toTuraevColors q
  refine (ColoredSurgeryProjection.normalizedKirbySum_insertKirbyCircle F rank D Δ hD hΔ same disk .positive p a).trans ?_
  have sig : R.link.signature = Q.link.signature :=
    (P.link.signature_insertKirbyCircle .positive disk.center disk.radius disk.positive disk.outside_link).trans
      (h.signature_eq_add_one_of_separatedDisk empty disk inside).symm
  unfold ColoredSurgeryProjection.normalizedKirbySum
  rw [eq,sig]

end FennRourkeInsertion
end Turaev94.KirbyCalculus
