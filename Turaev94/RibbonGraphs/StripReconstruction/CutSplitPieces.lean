/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitAnnuli
public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitRescaling
public import Turaev94.RibbonGraphs.StripReconstruction.CutSplitWords

/-!
# Numbered pieces of the two half-slabs

Each band contributes its consecutive material windows. A visited annulus
contributes the cyclic windows, and an unvisited annulus remains an annulus.
The new band and annulus indices retain their parent strands and hence their
colors. Each half uses the inverse of the stack's height compression.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

noncomputable section

/-- The material cut families of all strands in a ribbon surface at height `z`. -/
structure RibbonSurface.MaterialCuts (S : RibbonSurface k l) (z : ℝ) where
  band : ∀ b, MaterialCut (fun q ↦ ((S.band b).param q).2.2) z
  origin : Fin S.annuli → ℝ
  annulus : ∀ a, MaterialCut (fun q ↦ ((S.annulus a).param (origin a+q.2,q.1)).2.2) z

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Place the first gap at the midpoint and cut in material coordinates there.
The representative has the old word and the two shorter lists read on this cut. -/
theorem StandardProjection.SlicedProjection.exists_midplane_materialCuts (d : D.SlicedProjection)
    (h : 2 ≤ d.slices.events.length) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection)
      (j : v.CutIndex) (K : CutContext H (1/2) univ) (L : Slices E s K.colors) (U : Slices E K.colors t),
      v.cutHeight j = 1/2 ∧ Nonempty (H.surface.MaterialCuts (v.cutHeight j)) ∧
      H.isotopyClass = d.realization ∧ v.readWord = d.readWord ∧ v.slices = L.append U ∧
      L.events.length = 1 ∧ U.events.length + 1 = d.slices.events.length := by
  let i : d.CutIndex := ⟨0,by omega⟩
  obtain ⟨J,P,p,k,_,_,_,classJ,wordJ,index,half,extents,_,_,_⟩ := d.exists_sliced_midplane_cut_collar i
  obtain ⟨H,E,v,_,iso,word,he,_,_,_,bands,annuli⟩ := p.exists_sliced_material_cut k
  choose angles arcs using annuli
  have len := congrArg List.length he
  have orig := congrArg List.length extents
  simp only [SlicedProjection.eventExtents,List.length_map] at len orig
  let j : v.CutIndex := ⟨k.val,by simpa only [len] using k.isLt⟩
  have same : v.cutHeight j = p.cutHeight k := by
    have bound := k.isLt
    have eqAt (n : ℕ) (hn : n < v.slices.events.length) := List.getElem_of_eq he
      (i := n) (by simpa only [SlicedProjection.eventExtents,List.length_map] using hn)
    have lo := congrArg Prod.snd (eqAt k.val (by omega))
    have hi := congrArg Prod.fst (eqAt (k.val+1) (by omega))
    simp only [SlicedProjection.eventExtents,List.getElem_map] at lo hi
    change (_ + _) / 2 = (_ + _) / 2
    exact congrArg (· / 2) (congrArg₂ (· + ·) lo hi)
  have mid := same.trans half
  have cuts : Nonempty (H.surface.MaterialCuts (p.cutHeight k)) :=
    ⟨⟨fun b ↦ (bands b).some,angles,fun a ↦ (arcs a).some⟩⟩
  obtain ⟨K⟩ := v.nonempty_cutContext_cutHeight j
  have gap := v.cutHeight_mem_cutGap j
  rw [mid] at K gap
  obtain ⟨L,U,split,lo,hi⟩ := v.exists_slices_at_cut j gap K
  have first : j.val = 0 := index
  refine ⟨H,E,v,j,K,L,U,mid,same.symm ▸ cuts,iso.isotopyClass_eq.symm.trans classJ,word.trans wordJ,split,?_,?_⟩
  · rw [lo,List.length_take,first,len,orig]; omega
  · rw [hi,List.length_drop,first,len,orig]; omega

namespace RibbonSurface.MaterialCuts

variable (d : D.SlicedProjection) (i : d.CutIndex) (K : G.surface.MaterialCuts (d.cutHeight i))

/-- A band piece is indexed by a parent band or annulus and a consecutive window. -/
abbrev BandIndex {S : RibbonSurface k l} {z : ℝ} (K : S.MaterialCuts z) :=
  (Σ b, Fin ((K.band b).count+1)) ⊕ (Σ a, Fin (K.annulus a).count)

/-- An annular piece survives intact precisely when the cut has no visits. -/
abbrev AnnulusIndex {S : RibbonSurface k l} {z : ℝ} (K : S.MaterialCuts z) :=
  {a : Fin S.annuli // (K.annulus a).count = 0}

/-- The unscaled band chart on an indexed piece of the original surface. -/
def pieceBand : K.BandIndex → Band
  | .inl ⟨b,j⟩ => ((K.band b).window j).band (G.surface.band b) ((K.band b).window_inside j)
  | .inr ⟨a,j⟩ =>
    let cuts := K.annulus a
    let pos := Nat.zero_lt_of_lt j.isLt
    let two := MaterialCut.two_le_count_of_annulus_cut d i a cuts pos
    (cuts.annularWindow pos j).annulusBand (G.surface.annulus a) (cuts.annularWindow_short pos two j)

/-- The half containing the center of a connected cut piece. -/
def pieceHalf (P : SmoothPatch) (z : ℝ) : Base :=
  if (P.param (1/2,1/2)).2.2 < z then .bottom else .top

/-- Offset used by the stacking map of the selected half. -/
def offset : Base → ℝ
  | .bottom => 0
  | .top => 1/2

/-- Index a cut band in the half to which its open material rectangle belongs. -/
abbrev HalfBand (e : Base) := {b : K.BandIndex // pieceHalf (K.pieceBand d i b).toSmoothPatch (d.cutHeight i) = e}

/-- Index an intact annulus in the half containing it. -/
abbrev HalfAnnulus (e : Base) := {a : K.AnnulusIndex // pieceHalf (G.surface.annulus a.val).toSmoothPatch (d.cutHeight i) = e}

/-- Index a coupon in the half containing its frame. -/
abbrev HalfCoupon (e : Base) := {q : Fin G.surface.coupons // pieceHalf (G.surface.coupon q).toSmoothPatch (d.cutHeight i) = e}

/-- The actual numbered patches, rescaled from their half-slab to unit height. -/
def pieces (e : Base) : RibbonPieces where
  bands := Nat.card (K.HalfBand d i e)
  annuli := Nat.card (K.HalfAnnulus d i e)
  coupons := Nat.card (HalfCoupon d i e)
  band j := (K.pieceBand d i (((Finite.equivFin (K.HalfBand d i e)).symm j).val)).expand (offset e)
  annulus j := (G.surface.annulus (((Finite.equivFin (K.HalfAnnulus d i e)).symm j).val.val)).expand (offset e)
  coupon j := (G.surface.coupon (((Finite.equivFin (HalfCoupon d i e)).symm j).val)).expand (offset e)

/-- Object color inherited by a new band, including one opened from an annulus. -/
def pieceBandColor : K.BandIndex → C
  | .inl ⟨b,_⟩ => G.bandColor b
  | .inr ⟨a,_⟩ => G.annulusColor a

/-- The band colors in the numbering of a rescaled half. -/
def bandColor (e : Base) (j : Fin (K.pieces d i e).bands) : C :=
  K.pieceBandColor d i (((Finite.equivFin (K.HalfBand d i e)).symm j).val)

/-- The colors of annuli which survive in a rescaled half. -/
def annulusColor (e : Base) (j : Fin (K.pieces d i e).annuli) : C :=
  G.annulusColor (((Finite.equivFin (K.HalfAnnulus d i e)).symm j).val.val)

end RibbonSurface.MaterialCuts

end

end Turaev94.RibbonGraphs
