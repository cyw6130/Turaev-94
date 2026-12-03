/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Elementary
import Turaev94.RibbonGraphs.CategoryProofs.VerticalComponents
import Turaev94.RibbonGraphs.CategoryProofs.StackColors

/-!
# Stacking two vertical identities

The two half-height rectangles fill the original vertical band. The positive
transverse half-spaces and the lateral boundary selected by the direction
of the core also agree on both halves.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

private theorem halves (z : ℝ) :
    (2*z ∈ Icc (0:ℝ) 1 ∨ 2*z-1 ∈ Icc (0:ℝ) 1) ↔ z ∈ Icc (0:ℝ) 1 := by
  constructor
  · rintro (⟨h,h'⟩|⟨h,h'⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h,h'⟩
    rcases le_total (2*z) 1 with lo|hi
    · exact Or.inl ⟨by linarith, lo⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

private theorem union_compress_vertical (S : Set Space) (F : ℝ → ℝ → Prop)
    (h : ∀ x y z, (x,y,z) ∈ S ↔ F x y ∧ z ∈ Icc 0 1) :
    compressHeight 0 '' S ∪ compressHeight (1/2) '' S = S := by
  ext ⟨x,y,z⟩
  rw [mem_union, mem_compressHeight_image, mem_compressHeight_image, sub_zero,
    show 2*(z-1/2) = 2*z-1 by ring, h, h, h, ← and_or_left, halves]

private theorem stackedSupport_vertical {n : ℕ} (dir : Fin n → Base) :
    stackedSupport (verticalSurface dir) (verticalSurface dir) = (verticalSurface dir).support := by
  apply union_compress_vertical _ (fun x y ↦ ∃ i : Fin n, (x,y,0) ∈ standardInterval i 0)
  intro x y z
  rw [show (verticalSurface dir).support = (verticalPieces dir).support from rfl, mem_verticalPieces]
  exact and_congr_left' (exists_congr fun i ↦ mem_standardInterval_change_height i x y z 0)

private theorem directedSide_verticalBand {n : ℕ} (i : Fin n) (dir : Base) :
    compressHeight 0 '' (verticalBand i dir).directedSide ∪
      compressHeight (1/2) '' (verticalBand i dir).directedSide = (verticalBand i dir).directedSide := by
  let c : ℝ := if dir = .bottom then 1 else 0
  apply union_compress_vertical _ (fun x y ↦ x = (i.val : ℝ) + 1 - 1/10 + c/5 ∧ y = 0)
  intro x y z
  change (∃ t ∈ Icc (0 : ℝ) 1, rectangleParam i (c,t) = (x,y,z)) ↔ _
  simp only [rectangleParam_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,h⟩
  · rintro ⟨⟨rfl,rfl⟩,h⟩
    exact ⟨z,h,rfl,rfl,rfl⟩

private theorem mem_oriented_vertical {n : ℕ} (i : Fin n) (dir : Base) (p v : Space) :
    (p,v) ∈ (verticalBand i dir).orientedSupport ↔ p ∈ (verticalBand i dir).support ∧ v.2.1 < 0 := by
  change (∃ q ∈ unitSquare, rectangleParam i q = p ∧
    0 < orientedVolume (fderiv ℝ (rectangleParam i) q _) (fderiv ℝ (rectangleParam i) q _) v) ↔ _
  have hv (q : ℝ × ℝ) :
      (0 < orientedVolume (fderiv ℝ (rectangleParam i) q (1,0))
        (fderiv ℝ (rectangleParam i) q (0,1)) v) ↔ v.2.1 < 0 := by
    rw [rectangleParam_fderiv]
    change 0 < orientedVolume (1/5*1, 0, 0) (1/5*0, 0, 1) v ↔ _
    simp only [orientedVolume]
    constructor <;> intro h <;> linarith
  simp_rw [hv]
  constructor
  · rintro ⟨q,hq,he,hv⟩
    exact ⟨⟨q,hq,he⟩,hv⟩
  · rintro ⟨⟨q,hq,he⟩,hv⟩
    exact ⟨q,hq,he,hv⟩

private theorem orientedSupport_verticalBand {n : ℕ} (i : Fin n) (dir : Base) :
    let B := verticalBand i dir
    compressTangent 0 '' B.orientedSupport ∪ compressTangent (1/2) '' B.orientedSupport =
      B.orientedSupport := by
  let B := verticalBand i dir
  have hs : compressHeight 0 '' B.support ∪ compressHeight (1/2) '' B.support = B.support := by
    apply union_compress_vertical _ (fun x y ↦ (x,y,0) ∈ standardInterval i 0)
    intro x y z
    rw [mem_verticalBand_iff]
    exact and_congr_left' (mem_standardInterval_change_height i x y z 0)
  have image (a : ℝ) (p v : Space) :
      (p,v) ∈ compressTangent a '' B.orientedSupport ↔ p ∈ compressHeight a '' B.support ∧ v.2.1 < 0 := by
    constructor
    · rintro ⟨⟨x,w⟩,hx,h⟩
      have h' := (mem_oriented_vertical i dir x w).mp hx
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨mem_image_of_mem _ h'.1,h'.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,hv⟩
      refine ⟨(x,(v.1,v.2.1,2*v.2.2)), (mem_oriented_vertical ..).mpr ⟨hx,hv⟩, ?_⟩
      simp [compressTangent]
  ext ⟨p,v⟩
  change (_ ∨ _) ↔ _
  rw [image, image, ← or_and_right, ← mem_union, hs, mem_oriented_vertical]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The original colored vertical identity is already a representative of its self-composite. -/
theorem nonempty_stackedRepresentative_verticalTangle (s : List (SignedColor C)) :
    let V := (verticalTangle s).val
    Nonempty (StackedRepresentative V V V) := by
  let dir (i : Fin s.length) := strandStart s[i]
  let V := (verticalTangle s).val
  change Nonempty (StackedRepresentative V V V)
  constructor
  let closed := {A : JoinedBand V.surface V.surface // A.IsClosed V.surface V.surface}
  let empty (a : closed) : False := not_isClosed_verticalComponent dir a.val a.property
  letI : IsEmpty ((Fin V.surface.annuli ⊕ Fin V.surface.annuli) ⊕ closed) :=
    ⟨fun x ↦ match x with
      | .inl (.inl a) | .inl (.inr a) => Fin.elim0 a
      | .inr a => empty a⟩
  refine {
    bands := verticalOpenComponentEquiv dir
    annuli := Equiv.equivOfIsEmpty _ (Fin 0)
    coupons := Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0)
    support := (stackedSupport_vertical dir).symm
    band_orientation := fun A ↦ ?_
    band_direction := fun A ↦ ?_
    band_color := fun A ↦ ?_
    joined_annulus_orientation := fun A ↦ (empty A).elim
    joined_annulus_direction := fun A ↦ (empty A).elim
    joined_annulus_color := fun A ↦ (empty A).elim
    lower_annulus := fun i ↦ Fin.elim0 i
    upper_annulus := fun i ↦ Fin.elim0 i
    lower_coupon := fun i ↦ Fin.elim0 i
    upper_coupon := fun i ↦ Fin.elim0 i }
  · let F (b : StackBand V.surface V.surface) :=
      let d := stackBandData V V b
      compressTangent d.1 '' d.2.1.orientedSupport
    exact ((iUnion_verticalComponent dir F A.val).trans
      (orientedSupport_verticalBand (verticalComponentEquiv dir A.val) _)).symm
  · let F (b : StackBand V.surface V.surface) :=
      let d := stackBandData V V b
      compressHeight d.1 '' d.2.1.directedSide
    exact ((iUnion_verticalComponent dir F A.val).trans
      (directedSide_verticalBand (verticalComponentEquiv dir A.val) _)).symm
  · apply (JoinedBand.carriesColor_iff V V A.val _).mpr
    obtain ⟨A, hA⟩ := A
    induction A using Quotient.inductionOn with
    | _ b => cases b <;> rfl

end Turaev94.RibbonGraphs
