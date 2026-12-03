/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.CollarStretch
public import Turaev94.RibbonGraphs.CategoryLaws.PieceCollars

/-!
# Oriented bands under insertion of a vertical collar

The affine half containing the graph agrees with the ambient differential
away from the collar. In the collar both halves carry the same oriented
slots, including at their common plane.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

/-- Extend a height-independent collar through the half occupied by the identity. -/
theorem CollarStretch.image_oriented_collar {e : Base} {d : ℝ} (J : CollarStretch e d)
    (hd : 0 < d) (hd' : d ≤ 1) (S : Set (Space × Space)) (F : ℝ → ℝ → ℝ → Prop)
    (hs : ∀ x ∈ S, x.1 ∈ slab)
    (collar : ∀ (p w : Space), p ∈ slab → e.inwardHeight p.2.2 < 2*d →
      ((p,w) ∈ S ↔ F p.1 p.2.1 w.2.1)) :
    J.isotopy.tangentEndpoint '' S = compressTangent e.graphOffset '' S ∪
      compressTangent e.identityOffset '' {x : Space × Space | x.1 ∈ slab ∧ F x.1.1 x.1.2.1 x.2.2.1} := by
  let V := {x : Space × Space | x.1 ∈ slab ∧ F x.1.1 x.1.2.1 x.2.2.1}
  let K := compressTangent e.graphOffset '' S ∪ compressTangent e.identityOffset '' V
  have in_slab {p : Space} : p ∈ slab ↔ e.inwardHeight p.2.2 ∈ Icc 0 1 := (e.inwardHeight_mem _).symm
  have slices (p w : Space) (hslab : p ∈ slab) : J.isotopy.tangentEndpoint (p,w) ∈ K ↔ (p,w) ∈ S := by
    let x := J.isotopy.tangentEndpoint (p,w)
    let g := expandTangent e.graphOffset x
    let v := expandTangent e.identityOffset x
    let z := e.inwardHeight p.2.2
    have hg : e.inwardHeight g.1.2.2 = 2*J.height z-1 :=
      (e.inwardHeight_expand_graph x).trans (congrArg (fun h ↦ 2*h-1) (J.inward p))
    have hv : e.inwardHeight v.1.2.2 = 2*J.height z :=
      (e.inwardHeight_expand_identity x).trans (congrArg (2*·) (J.inward p))
    have faces (a : ℝ) : F (expandTangent a x).1.1 (expandTangent a x).1.2.1
        (expandTangent a x).2.2.1 ↔ F p.1 p.2.1 w.2.1 := by
      change F (J.isotopy.endpoint p).1 (J.isotopy.endpoint p).2.1
        (J.isotopy.tangentEndpoint (p,w)).2.2.1 ↔ _
      rw [(J.horizontal p).1, (J.horizontal p).2, J.transverse]
    change (x ∈ compressTangent e.graphOffset '' S ∨ x ∈ compressTangent e.identityOffset '' V) ↔ _
    rw [mem_compressTangent_image, mem_compressTangent_image]
    change (g ∈ S ∨ v.1 ∈ slab ∧ _) ↔ _
    rw [faces e.identityOffset]
    by_cases far : d < z
    · have hfar := J.tangentEndpoint_eq p w far
      have he : g = (p,w) := by
        change expandTangent _ (J.isotopy.tangentEndpoint _) = _
        rw [hfar, expandTangent_compressTangent]
      have hv' : ¬ v.1 ∈ slab := by
        intro h
        have h₁ := (in_slab.mp h).2
        rw [hv, J.affine z far.le] at h₁
        linarith
      simp only [he, hv', false_and, or_false]
    · have hz : z ≤ d := le_of_not_gt far
      have h0 : 0 ≤ J.height z := J.zero ▸ J.mono.monotone (in_slab.mp hslab).1
      have hbound := (J.mono.monotone hz).trans_eq (J.affine d le_rfl)
      have hgc (hgslab : g.1 ∈ slab) : g ∈ S ↔ F p.1 p.2.1 w.2.1 :=
        (collar g.1 g.2 hgslab (by rw [hg]; linarith)).trans (faces e.graphOffset)
      rw [collar p w hslab (show z < 2*d by linarith)]
      constructor
      · rintro (h|h)
        · exact (hgc (hs g h)).mp h
        · exact h.2
      · intro h
        rcases le_total (2*J.height z) 1 with below|above
        · exact Or.inr ⟨in_slab.mpr ⟨by rw [hv]; linarith, hv.trans_le below⟩,h⟩
        · exact Or.inl ((hgc (in_slab.mpr ⟨by rw [hg]; linarith, by rw [hg]; linarith⟩)).mpr h)
  change J.isotopy.tangentEndpoint '' S = K
  ext y
  constructor
  · rintro ⟨⟨p,w⟩,hp,rfl⟩
    exact (slices p w (hs _ hp)).mpr hp
  · intro hy
    have out : y.1 ∈ slab := by
      obtain ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ := hy
      · have bounds := hs x hx
        cases e <;> exact ⟨by dsimp [compressTangent, compressHeight, Base.graphOffset]; linarith [bounds.1],
          by dsimp [compressTangent, compressHeight, Base.graphOffset]; linarith [bounds.2]⟩
      · have bounds := hx.1
        cases e <;> exact ⟨by dsimp [compressTangent, compressHeight, Base.identityOffset]; linarith [bounds.1],
          by dsimp [compressTangent, compressHeight, Base.identityOffset]; linarith [bounds.2]⟩
    let t := J.isotopy.symm.tangentEndpoint y
    have ht : t.1 ∈ slab := J.isotopy.inv_maps_slab 1 ⟨zero_le_one,le_rfl⟩ out
    have he : J.isotopy.tangentEndpoint t = y := J.isotopy.symm.leftInvOn_tangentEndpoint out
    exact ⟨t, (slices t.1 t.2 ht).mp (he ▸ hy),he⟩

end Turaev94.RibbonGraphs

