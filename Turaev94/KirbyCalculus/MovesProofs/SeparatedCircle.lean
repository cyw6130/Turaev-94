/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.KirbyCircleProjection
import Turaev94.KirbyCalculus.InvarianceProofs.SeparatedDiskPosition
import Turaev94.KirbyCalculus.MovesProofs.LocalizedMotion
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Adding a sliced Kirby circle to the left of a prescribed drawing

Localize the original spatial isotopy on the whole input pair. Curl the new
circle beyond its support, in any prescribed bottom strip of the slab.
This keeps the endpoint of the original drawing on every old core and patch.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory RibbonGraphs StandardProjection Set Real

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {m : ℕ} {P : SurgeryPair C m} {color : Fin m → C}

/-- The signed annulus can be put below height `b` and to the left of any
specified abscissa while realizing the prescribed ambient motion on the old pair. -/
theorem exists_sliced_circle_left (p : ColoredSurgeryProjection P color)
    (disk : P.SeparatedDisk) (s : KirbySign) (X : C) (left : ℝ) {b : ℝ} (hb : 0 < b) (h₁ : b ≤ 1) :
    ∃ (A : Annulus) (bb : A.IsBlackboard) (inside : ∀ x ∈ A.support, x.2.2 ∈ Ioo (0 : ℝ) 1)
      (D : StandardProjection (A.singleGraph bb inside X)) (d : D.SlicedProjection) (J : SpaceIsotopy),
      (∀ x ∈ A.support, x.1 < left ∧ x.2.2 < b) ∧
      WordEquiv true d.readWord (s.curledCircleWord X) ∧ annulusWrithe d (0 : Fin 1) = s.framing ∧
      (∀ θ, directedCircle A θ = J.forward (1,(P.insertKirbyCircle disk s).link.curve 0 θ)) ∧
      EqOn (fun x ↦ J.forward (1,x)) (fun x ↦ p.ambient.forward (1,x))
        ((⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support) := by
  let S := (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support
  have hc : IsCompact S := (isCompact_iUnion P.link.isCompact_range_curve).union P.graph.surface.isCompact
  obtain ⟨I,B,hB,moved,still⟩ := p.ambient.exists_compactly_supported_endpoint hc
  obtain ⟨v,bound⟩ := (hc.union hB).bddBelow_image (f := (Prod.fst : Space → ℝ)) continuous_fst.continuousOn
  let x₀ := min v left - 2
  let r := b/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r ≤ 1/4 := by dsimp [r]; linarith
  let c : ℂ := ⟨x₀,b/2⟩
  have small : x₀ + r < v ∧ x₀ + r < left := by
    dsimp [x₀]; constructor <;> linarith [min_le_left v left,min_le_right v left]
  have outside (x : RibbonGraphs.Space) (hx : x ∈ S) : r < dist (⟨x.1,x.2.2⟩ : ℂ) c := by
    have le := bound (mem_image_of_mem Prod.fst (Or.inl hx : x ∈ S ∪ B))
    rw [Complex.dist_eq]
    have h := Complex.abs_re_le_norm ((⟨x.1,x.2.2⟩ : ℂ) - c)
    change |x.1-x₀| ≤ _ at h
    change v ≤ x.1 at le
    linarith [small.1,le_abs_self (x.1-x₀)]
  let target : P.SeparatedDisk := {
    center := c, radius := r, positive := hr
    outside_link := fun ⟨i,t⟩ ↦ outside (P.link.curve i t) (.inl (mem_iUnion.mpr ⟨i,t.val,rfl⟩))
    outside_graph := fun x hx ↦ outside x (.inr hx) }
  obtain ⟨K,fixed,curl⟩ := disk.exists_isotopy_curledUnknot_at target s
  let L := s.curledUnknot c r hr
  let U := {x : RibbonGraphs.Space | x.1 < min v left ∧ x.2.2 ∈ Ioo (0 : ℝ) b}
  have near : range (L.curve 0) ⊆ U := by
    rintro _ ⟨t,rfl⟩
    change x₀ + r * (cos t * sin (sin t)) < min v left ∧
      0 < b/2 + r * sin t ∧ b/2 + r * sin t < b
    have hcos : cos t * sin (sin t) ≤ 1 :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_cos_le_one t) (abs_nonneg _)).trans
          (by simpa only [one_mul] using abs_sin_le_one (sin t)))
    dsimp only [x₀,r] at *
    constructor
    · nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hcos)]
    · constructor <;> nlinarith [mul_nonneg hb.le (sub_nonneg.mpr (sin_le_one t)),
        mul_nonneg hb.le (show 0 ≤ sin t + 1 by linarith [neg_one_le_sin t])]
  obtain ⟨A,_,_,dir,sub,param,core,bb⟩ := L.exists_annulus 0 0 U
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_Ioo.preimage continuous_snd.snd)) near
  have inside (x : RibbonGraphs.Space) (hx : x ∈ A.support) : x.2.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨(sub hx).2.1,(sub hx).2.2.trans_le h₁⟩
  have turns (t : ℝ) : A.param (t,1/2) = L.curve 0 (2*π*t) := by
    rw [param]
    simp only [sub_self,mul_zero,LinkProjection.ribbonStrip,zero_smul,add_zero]
  obtain ⟨d,word⟩ := KirbySign.exists_slicing_curledUnknot (bb rfl) inside X s c r hr turns dir
  refine ⟨A,bb rfl,inside,_,d,K.trans I,fun _ hx ↦
    ⟨(sub hx).1.trans_le (min_le_right ..),(sub hx).2.2⟩,word,?_,?_,?_⟩
  · exact (annulusWrithe_eq_writhe_of_core (G := A.singleGraph (bb rfl) inside X) (0 : Fin 1) L 0 turns d).trans
      (KirbySign.writhe_curledUnknot ..)
  · intro θ
    change directedCircle A θ = I.forward (1,K.forward (1,_))
    rw [curl,core]
    apply (still 1 (L.curve 0 θ) _).symm
    intro hx
    exact ((near ⟨θ,rfl⟩).1.trans_le (min_le_left ..)).not_ge
      (bound (mem_image_of_mem Prod.fst (Or.inr hx : L.curve 0 θ ∈ S ∪ B)))
  · intro x hx
    have hx' : x ∈ range P.link.lifted ∪ P.graph.surface.support := by
      obtain h | h := hx
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact .inl (P.link.range_curve_subset_range_lifted i hi)
      · exact .inr h
    exact (congrArg (fun y ↦ I.forward (1,y)) (fixed 1 x hx')).trans (moved x hx)

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
