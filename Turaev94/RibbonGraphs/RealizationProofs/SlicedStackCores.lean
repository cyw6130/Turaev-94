/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackParameters

/-!
# Core correspondences on both halves of a stacked surface

The old annuli use height compression with unchanged angular parameter.
The open and cyclic chains use their directed strip parameters. These
correspondences cover the complete core point sets in both directions.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection StackAssembly
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t a b : List (SignedColor C)}
    {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    {K : ColoredRibbonSurface C a b}

private theorem compression_annulus {i : Fin G.surface.annuli} {j : Fin K.surface.annuli}
    (off m : ℝ) (e : Base) (eq : K.surface.annulus j = (G.surface.annulus i).compress off)
    (col : K.annulusColor j = G.annulusColor i) (u : {t : ℝ // t ∈ Ico (0:ℝ) 1}) :
    Nonempty (CoreCompression G K e off m ⟨.inr i,u⟩ ⟨.inr j,u⟩) := by
  have he (x : ℝ) : K.surface.coreCurve (.inr j) x =
      compressHeight off (G.surface.coreCurve (.inr i) x) := by
    change (K.surface.annulus j).param (x,1/2) = _
    rw [eq]
    rfl
  refine ⟨⟨id,contDiff_id,rfl,?_,col,fun _ ↦ trivial,0,1,zero_lt_one,
    ⟨u.property.1,u.property.2.le⟩,Eventually.of_forall (fun x ↦ congrArg (fun v : Space ↦ v.2.2) (he x)),
    fun _ ↦ Eventually.of_forall he⟩⟩
  change 0 < (K.surface.direction (.inr j) * deriv id u.val) * G.surface.direction (.inr i)
  rw [deriv_id,mul_one]
  simp only [RibbonSurface.direction,eq,Annulus.compress]
  split <;> norm_num

namespace ChainPieces

variable (P : ChainPieces G H) {m n : ℝ}
    (lo : ∀ i, ∃ τ, (P.band (.inl i)).TracksCompressedCore (G.surface.band i) 0 .top m τ)
    (hi : ∀ i, ∃ τ, (P.band (.inr i)).TracksCompressedCore (H.surface.band i) (1/2) .bottom n τ)

private theorem lower_annulus_compression (i : Fin G.surface.annuli)
    (u : {t : ℝ // t ∈ Ico (0:ℝ) 1}) :
    Nonempty (CoreCompression G P.stack .top 0 m ⟨.inr i,u⟩
      ⟨.inr (annulusEquiv G H (.inl (.inl i))),u⟩) := by
  apply compression_annulus
  · rw [P.stack_annulus]
    rfl
  · change annulusColor G H (annulusEquiv G H _) = _
    simp [annulusColor]

private theorem upper_annulus_compression (i : Fin H.surface.annuli)
    (u : {t : ℝ // t ∈ Ico (0:ℝ) 1}) :
    Nonempty (CoreCompression H P.stack .bottom (1/2) n ⟨.inr i,u⟩
      ⟨.inr (annulusEquiv G H (.inl (.inr i))),u⟩) := by
  apply compression_annulus
  · rw [P.stack_annulus]
    rfl
  · change annulusColor G H (annulusEquiv G H _) = _
    simp [annulusColor]

include lo in
theorem exists_lower_compression (p : G.surface.CorePoint) :
    ∃ q, Nonempty (CoreCompression G P.stack .top 0 m p q) := by
  obtain ⟨i|i,u⟩ := p
  · obtain ⟨τ,hτ⟩ := lo i
    obtain ⟨z,hz,he⟩ := (τ.bijOn_directedTime (G.surface.band i).start).surjOn u.property
    obtain ⟨q,⟨c⟩⟩ := P.exists_stripParameter (.inl i) z hz
    have h := hτ.exists_compression (G := G) (q := q) c.count_pos z hz c.coordinate c.germ c.direction c.color c.interior
    have e : (⟨_,(τ.bijOn_directedTime (G.surface.band i).start).mapsTo hz⟩ :
        {u : ℝ // u ∈ G.surface.coreDomain (.inl i)}) = u := Subtype.ext he
    cases e
    exact ⟨q,h⟩
  · exact ⟨_,P.lower_annulus_compression i u⟩

include hi in
theorem exists_upper_compression (p : H.surface.CorePoint) :
    ∃ q, Nonempty (CoreCompression H P.stack .bottom (1/2) n p q) := by
  obtain ⟨i|i,u⟩ := p
  · obtain ⟨τ,hτ⟩ := hi i
    obtain ⟨z,hz,he⟩ := (τ.bijOn_directedTime (H.surface.band i).start).surjOn u.property
    obtain ⟨q,⟨c⟩⟩ := P.exists_stripParameter (.inr i) z hz
    have h := hτ.exists_compression (G := H) (q := q) c.count_pos z hz c.coordinate c.germ c.direction c.color c.interior
    have e : (⟨_,(τ.bijOn_directedTime (H.surface.band i).start).mapsTo hz⟩ :
        {u : ℝ // u ∈ H.surface.coreDomain (.inl i)}) = u := Subtype.ext he
    cases e
    exact ⟨q,h⟩
  · exact ⟨_,P.upper_annulus_compression i u⟩

include lo hi in
theorem compression_cases (q : P.stack.surface.CorePoint) :
    (∃ p, Nonempty (CoreCompression G P.stack .top 0 m p q)) ∨
      ∃ p, Nonempty (CoreCompression H P.stack .bottom (1/2) n p q) := by
  have joined {A : JoinedBand G.surface H.surface} (hs : q.1 = P.joinedStrand A) :
      (∃ p, Nonempty (CoreCompression G P.stack .top 0 m p q)) ∨
      ∃ p, Nonempty (CoreCompression H P.stack .bottom (1/2) n p q) := by
    obtain ⟨i|i,z,hz,⟨c⟩⟩ := P.stripParameter_of_joinedStrand hs
    · obtain ⟨_,hτ⟩ := lo i
      exact .inl ⟨_,hτ.exists_compression c.count_pos z hz c.coordinate c.germ c.direction c.color c.interior⟩
    · obtain ⟨_,hτ⟩ := hi i
      exact .inr ⟨_,hτ.exists_compression c.count_pos z hz c.coordinate c.germ c.direction c.color c.interior⟩
  obtain ⟨i|i,u⟩ := q
  · obtain ⟨A,rfl⟩ := (bandEquiv G H).surjective i
    exact joined (A := A.val) (by simp [joinedStrand,A.property])
  · obtain ⟨(i|i)|A,rfl⟩ := (annulusEquiv G H).surjective i
    · exact .inl ⟨_,P.lower_annulus_compression i u⟩
    · exact .inr ⟨_,P.upper_annulus_compression i u⟩
    · exact joined (A := A.val) (by simp [joinedStrand,A.property])

end ChainPieces

/-- The geometric stack admits charts locally tracking all the old directed
core parameters, including on components that close at the seam. -/
theorem exists_stack_core_compression (G : ColoredRibbonSurface C r s) (H : ColoredRibbonSurface C s t)
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    ∃ K : ColoredRibbonSurface C r t, Nonempty (StackedRepresentative G H K) ∧
      (∀ p, ∃ q, Nonempty (CoreCompression G K .top 0 m p q)) ∧
      (∀ p, ∃ q, Nonempty (CoreCompression H K .bottom (1/2) n p q)) ∧
      ∀ q, (∃ p, Nonempty (CoreCompression G K .top 0 m p q)) ∨
        ∃ p, Nonempty (CoreCompression H K .bottom (1/2) n p q) := by
  obtain ⟨P,lo,hi⟩ := exists_sliced_chainPieces G H hm hn
  exact ⟨P.stack,P.nonempty_stackedRepresentative,P.exists_lower_compression lo,
    P.exists_upper_compression hi,P.compression_cases lo hi⟩

end Turaev94.RibbonGraphs
