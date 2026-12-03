/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.ThroughBands
public import Turaev94.RibbonGraphs.RealizationProofs.CompressedCharts
public import Turaev94.RibbonGraphs.RealizationProofs.Stacking
public import Turaev94.RibbonGraphs.Elementary

/-!
# Colored matching for cancelling pairs of through-band diagrams

An ambient isotopy drawing the two halves of each band identifies the vertical tangle
with every decorated representative of the stack. The relative boundary condition fixes
both bases pointwise. The signed colors specify the starting end, and the stacked colors
are read from the lower through bands.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C t s}
  {K : ColoredRibbonSurface C s s}

/-- For through-band pairs with no coupons or old annuli, a chartwise drawing of the
compressed stack gives a colored relative ambient isotopy of the full representatives. -/
theorem ThroughBands.ambientIsotopic_vertical (T : ThroughBands (Fin s.length) G.surface H.surface)
    (S : StackedRepresentative G H K) (I : AmbientIsotopy)
    (ga : G.surface.annuli = 0) (ha : H.surface.annuli = 0)
    (gc : G.surface.coupons = 0) (hc : H.surface.coupons = 0)
    (color : ∀ i, G.bandColor (T.lower i) = strandColor s[i])
    (lo : ∀ i p, p ∈ unitSquare → I.endpoint (rectangleParam i (p.1,p.2/2)) =
      compressHeight 0 ((G.surface.band (T.lower i)).param p))
    (hi : ∀ i p, p ∈ unitSquare → I.endpoint (rectangleParam i (p.1,1/2+p.2/2)) =
      compressHeight (1/2) ((H.surface.band (T.upper i)).param p)) :
    AmbientIsotopic (verticalTangle s).val K := by
  let b := T.openComponentEquiv.trans S.bands
  let J := (verticalTangle s).val
  have ori (i : Fin s.length) :
      I.tangentEndpoint '' (J.surface.band i).orientedSupport = (K.surface.band (b i)).orientedSupport := by
    have h := S.band_orientation (T.openComponentEquiv i)
    apply Eq.trans _ h.symm
    apply (I.image_verticalBand_of_halves i (strandStart s[i]) _ _ (lo i) (hi i)).trans
    exact (T.iUnion_component i (fun k ↦
      compressTangent (stackBandData G H k).1 '' (stackBandData G H k).2.1.orientedSupport)).symm
  have col (i : Fin s.length) : J.bandColor i = K.bandColor (b i) :=
    (color i).symm.trans (S.band_color (T.openComponentEquiv i) (.inl (T.lower i)) rfl)
  have ann (i : Fin K.surface.annuli) : False := by
    obtain ⟨(j|j)|j,rfl⟩ := S.annuli.surjective i
    · exact (Fin.cast ga j).elim0
    · exact (Fin.cast ha j).elim0
    · exact T.not_isClosed _ j.property
  have cp (i : Fin K.surface.coupons) : False := by
    obtain ⟨j|j,rfl⟩ := S.coupons.surjective i
    · exact (Fin.cast gc j).elim0
    · exact (Fin.cast hc j).elim0
  let : IsEmpty (Fin K.surface.annuli) := ⟨ann⟩
  let : IsEmpty (Fin K.surface.coupons) := ⟨cp⟩
  refine ⟨I,⟨{
    bands := b
    annuli := Equiv.equivOfIsEmpty (Fin 0) _
    coupons := Equiv.equivOfIsEmpty (Fin 0) _
    band_surface := ori
    band_bases := ?_
    band_color := col
    annulus_surface := fun q ↦ q.elim0
    annulus_direction := fun q ↦ q.elim0
    annulus_color := fun q ↦ q.elim0
    coupon_surface := fun q ↦ q.elim0
    coupon_bases := fun q ↦ q.elim0
    coupon_attachments := fun q ↦ q.elim0
    coupon_boundary := fun q ↦ q.elim0
    coupon_color := fun q ↦ q.elim0 }⟩⟩
  intro i
  change Fin s.length at i
  have hsup : I.endpoint '' (J.surface.band i).support = (K.surface.band (b i)).support := by
    calc
      _ = I.endpoint '' (Prod.fst '' (J.surface.band i).orientedSupport) :=
        congrArg (I.endpoint '' ·) (J.surface.band_support_eq_image i)
      _ = Prod.fst '' (I.tangentEndpoint '' (J.surface.band i).orientedSupport) := by
        rw [image_image,image_image]; rfl
      _ = _ := (congrArg (Prod.fst '' ·) (ori i)).trans (K.surface.band_support_eq_image (b i)).symm
  have hbase (e : Base) : EqOn I.endpoint id ((J.surface.band i).base e) := by
    intro p hp
    apply I.fixed 1 ⟨zero_le_one,le_rfl⟩
    change p ∈ (verticalBand i (strandStart s[i])).base e at hp
    rw [verticalBand_base] at hp
    cases e
    · exact Or.inl hp.2.2
    · exact Or.inr hp.2.2
  obtain ⟨E,hstart,hbases⟩ := band_bases_of_base_subset (G := J) (H := K) (b := i) (d := b i)
    (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (fun e ↦ by
      rw [← hsup,← (hbase e).image_eq_self]
      exact image_mono ((J.surface.band i).base_subset_support e))
  exact ⟨E,hstart,fun e ↦ (hbase e).image_eq_self.trans (hbases e)⟩

end Turaev94.RibbonGraphs
