/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitPieces

/-!
# Supports of the cut pieces

In each material fiber the cut rectangles cover the parent support. On a
closed strand this includes integer shifts of angular parameters. Restacking
the numbered half-slab patches therefore recovers the full original support.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory StandardProjection

noncomputable section

namespace StrandWindow

theorem band_support (W : StrandWindow) (B : Band) (inside) :
    (W.band B inside).support =
      {x | ∃ u ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (W.lower u) (W.upper u), B.param (u,t) = x} := by
  ext x
  constructor
  · rintro ⟨⟨u,v⟩,hp,rfl⟩
    exact ⟨u,hp.1,_,W.mem_window hp.1 hp.2,rfl⟩
  · rintro ⟨u,hu,t,ht,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (W.range_parameter u hu).symm ▸ ht
    exact ⟨(u,v),⟨hu,hv⟩,rfl⟩

theorem annulusBand_support (W : StrandWindow) (A : Annulus) (short) :
    (W.annulusBand A short).support =
      {x | ∃ u ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (W.lower u) (W.upper u), A.param (t,u) = x} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,(turn_mem hp).1,_,W.mem_window (turn_mem hp).1 hp.2,rfl⟩
  · rintro ⟨u,hu,t,ht,rfl⟩
    obtain ⟨v,hv,rfl⟩ := (W.range_parameter u hu).symm ▸ ht
    refine ⟨(1-u,v),turn_mem (p := (u,v)) ⟨hu,hv⟩,?_⟩
    simp only [annulusBand,annulusMap,bandMap,turn,comp_apply,sub_sub_cancel]

end StrandWindow

namespace MaterialCut

theorem mem_band_support_iff {B : Band} {z : ℝ} (K : MaterialCut (fun q ↦ (B.param q).2.2) z)
    (x : Space) : x ∈ B.support ↔ ∃ j, x ∈ ((K.window j).band B (K.window_inside j)).support := by
  constructor
  · rintro ⟨⟨u,t⟩,hp,rfl⟩
    obtain ⟨j,hj⟩ := K.exists_mem_window u t hp.2
    exact ⟨j,(StrandWindow.band_support ..).symm ▸ ⟨u,hp.1,t,hj,rfl⟩⟩
  · rintro ⟨j,hx⟩
    rw [StrandWindow.band_support] at hx
    obtain ⟨u,hu,t,ht,rfl⟩ := hx
    exact ⟨(u,t),⟨hu,K.window_inside j u hu ht⟩,rfl⟩

theorem mem_annulus_support_iff {A : Annulus} {θ z : ℝ}
    (K : MaterialCut (fun q ↦ (A.param (θ+q.2,q.1)).2.2) z) (pos : 0 < K.count)
    (two : 2 ≤ K.count) (x : Space) : x ∈ A.support ↔ ∃ j,
      x ∈ ((K.annularWindow pos j).annulusBand A (K.annularWindow_short pos two j)).support := by
  have norm (t u : ℝ) (hu : u ∈ Icc 0 1) : A.param (toIcoMod zero_lt_one 0 t,u) = A.param (t,u) :=
    (A.periodic u hu).sub_zsmul_eq _
  constructor
  · rintro ⟨⟨t,u⟩,dom,rfl⟩
    obtain ⟨j,w,hw,eq⟩ := K.exists_mem_annularWindow pos u t
    have same := (norm w u dom.2).symm.trans ((congrArg (fun a ↦ A.param (a,u)) eq).trans (norm t u dom.2))
    exact ⟨j,(StrandWindow.annulusBand_support ..).symm ▸ ⟨u,dom.2,w,hw,same⟩⟩
  · rintro ⟨j,hx⟩
    rw [StrandWindow.annulusBand_support] at hx
    obtain ⟨u,hu,t,_,rfl⟩ := hx
    exact ⟨(toIcoMod zero_lt_one 0 t,u),⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one _),hu⟩,norm t u hu⟩

end MaterialCut

theorem image_compressHeight_expandHeight (a : ℝ) (S : Set Space) :
    compressHeight a '' (expandHeight a '' S) = S := by
  rw [image_image]
  simp only [compressHeight_expandHeight,image_id']

namespace RibbonSurface.MaterialCuts

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
  (d : D.SlicedProjection) (i : d.CutIndex) (K : G.surface.MaterialCuts (d.cutHeight i))

/-- Membership in the full parent surface, using the indices of the material
pieces before they are assigned to the two halves. -/
theorem mem_support_iff_piece (x : Space) :
    x ∈ G.surface.support ↔ ((∃ b, x ∈ (K.pieceBand d i b).support) ∨
      ∃ a : K.AnnulusIndex, x ∈ (G.surface.annulus a.val).support) ∨
      ∃ q, x ∈ (G.surface.coupon q).support := by
  simp only [RibbonPieces.support,mem_union,mem_iUnion]
  apply or_congr_left
  constructor
  · rintro (⟨b,hb⟩|⟨a,ha⟩)
    · obtain ⟨j,hj⟩ := ((K.band b).mem_band_support_iff x).mp hb
      exact .inl ⟨.inl ⟨b,j⟩,hj⟩
    · rcases Nat.eq_zero_or_pos (K.annulus a).count with zero | pos
      · exact .inr ⟨⟨a,zero⟩,ha⟩
      · have two := MaterialCut.two_le_count_of_annulus_cut d i a (K.annulus a) pos
        obtain ⟨j,hj⟩ := ((K.annulus a).mem_annulus_support_iff pos two x).mp ha
        exact .inl ⟨.inr ⟨a,j⟩,hj⟩
  · rintro (⟨⟨b,j⟩|⟨a,j⟩,hj⟩|⟨a,ha⟩)
    · exact .inl ⟨b,((K.band b).mem_band_support_iff x).mpr ⟨j,hj⟩⟩
    · let pos := Nat.zero_lt_of_lt j.isLt
      exact .inr ⟨a,((K.annulus a).mem_annulus_support_iff pos
        (MaterialCut.two_le_count_of_annulus_cut d i a _ pos) x).mpr ⟨j,hj⟩⟩
    · exact .inr ⟨a.val,ha⟩

/-- Membership in one compressed half is membership in an original indexed
piece assigned to this half. -/
theorem mem_compress_pieces_iff (e : Base) (x : Space) :
    x ∈ compressHeight (offset e) '' (K.pieces d i e).support ↔
      ((∃ b : K.HalfBand d i e, x ∈ (K.pieceBand d i b.val).support) ∨
       ∃ a : K.HalfAnnulus d i e, x ∈ (G.surface.annulus a.val.val).support) ∨
       ∃ q : HalfCoupon d i e, x ∈ (G.surface.coupon q.val).support := by
  have idx {ι : Type} [Finite ι] (P : ι → SmoothPatch) :
      (⋃ j : Fin (Nat.card ι), compressHeight (offset e) ''
        ((P ((Finite.equivFin ι).symm j)).expand (offset e)).support) =
      ⋃ j : ι, (P j).support := by
    simp_rw [SmoothPatch.expand_support,image_compressHeight_expandHeight]
    exact (Finite.equivFin ι).symm.surjective.iUnion_comp (fun j ↦ (P j).support)
  unfold RibbonPieces.support
  simp only [image_union,image_iUnion]
  erw [idx (fun b : K.HalfBand d i e ↦ (K.pieceBand d i b.val).toSmoothPatch),
    idx (fun a : K.HalfAnnulus d i e ↦ (G.surface.annulus a.val.val).toSmoothPatch),
    idx (fun q : HalfCoupon d i e ↦ (G.surface.coupon q.val).toSmoothPatch)]
  simp only [mem_union,mem_iUnion]

/-- Compressing the two numbered families recovers the entire embedded surface. -/
theorem union_compress_pieces :
    compressHeight 0 '' (K.pieces d i .bottom).support ∪
      compressHeight (1/2) '' (K.pieces d i .top).support = G.surface.support := by
  ext x
  rw [mem_union,K.mem_support_iff_piece d i]
  change (_ ∈ compressHeight (offset .bottom) '' _ ∨ _ ∈ compressHeight (offset .top) '' _) ↔ _
  rw [K.mem_compress_pieces_iff d i,K.mem_compress_pieces_iff d i]
  constructor
  · rintro (h|h) <;> rcases h with ((⟨b,hb⟩|⟨a,ha⟩)|⟨q,hq⟩)
    all_goals first | exact .inl (.inl ⟨b.val,hb⟩) | exact .inl (.inr ⟨a.val,ha⟩) | exact .inr ⟨q.val,hq⟩
  · rintro ((⟨b,hb⟩|⟨a,ha⟩)|⟨q,hq⟩)
    · cases he : pieceHalf (K.pieceBand d i b).toSmoothPatch (d.cutHeight i)
      · exact .inl (.inl (.inl ⟨⟨b,he⟩,hb⟩))
      · exact .inr (.inl (.inl ⟨⟨b,he⟩,hb⟩))
    · cases he : pieceHalf (G.surface.annulus a.val).toSmoothPatch (d.cutHeight i)
      · exact .inl (.inl (.inr ⟨⟨a,he⟩,ha⟩))
      · exact .inr (.inl (.inr ⟨⟨a,he⟩,ha⟩))
    · cases he : pieceHalf (G.surface.coupon q).toSmoothPatch (d.cutHeight i)
      · exact .inl (.inr ⟨⟨q,he⟩,hq⟩)
      · exact .inr (.inr ⟨⟨q,he⟩,hq⟩)

end RibbonSurface.MaterialCuts

end

end Turaev94.RibbonGraphs
