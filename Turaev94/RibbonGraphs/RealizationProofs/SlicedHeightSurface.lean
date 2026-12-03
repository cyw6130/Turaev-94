/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightPieces
import Mathlib.Tactic.Linarith

/-!
# Transport of a colored graph with its coupon incidences

A smooth slab isotopy which is stationary on boundary collars takes an entire
ribbon graph to another presentation. The same parameter-domain intervals mark
each ordered coupon attachment. This gives an endpoint matching for every color.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightShift.Deformation

open Set CategoryTheory

noncomputable section

variable {k l : ℕ} (I : Deformation) (G : RibbonSurface k l)

private theorem band_slab (i : Fin G.bands) : (G.band i).support ⊆ slab :=
  fun p hp ↦ G.in_slab p (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,hp⟩)))

private theorem annulus_slab (i : Fin G.annuli) : (G.annulus i).support ⊆ slab :=
  fun p hp ↦ G.in_slab p (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hp⟩)))

private theorem coupon_slab (i : Fin G.coupons) : (G.coupon i).support ⊆ slab :=
  fun p hp ↦ G.in_slab p (Or.inr (mem_iUnion.mpr ⟨i,hp⟩))

/-- Map all pieces with their original numbering. -/
def mapPieces : RibbonPieces where
  bands := G.bands
  annuli := G.annuli
  coupons := G.coupons
  band i := I.mapBand (G.band i) fun p hp ↦ G.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))
  annulus i := I.mapAnnulus (G.annulus i) fun p hp ↦
    G.in_slab p (.inl (.inr (mem_iUnion.mpr ⟨i,hp⟩)))
  coupon i := I.mapCoupon (G.coupon i) fun p hp ↦ G.in_slab p (.inr (mem_iUnion.mpr ⟨i,hp⟩))

theorem map_band_support (i : Fin G.bands) :
    ((I.mapPieces G).band i).support = I.endpoint '' (G.band i).support :=
  I.mapPatch_support _ (band_slab G i)

theorem map_annulus_support (i : Fin G.annuli) :
    ((I.mapPieces G).annulus i).support = I.endpoint '' (G.annulus i).support :=
  I.mapPatch_support _ (annulus_slab G i)

theorem map_coupon_support (i : Fin G.coupons) :
    ((I.mapPieces G).coupon i).support = I.endpoint '' (G.coupon i).support :=
  I.mapPatch_support _ (coupon_slab G i)

theorem mapPieces_support : (I.mapPieces G).support = I.endpoint '' G.support := by
  simp only [RibbonPieces.support,image_union,image_iUnion]
  rw [show (⋃ i, ((I.mapPieces G).band i).support) = _ from iUnion_congr (I.map_band_support G),
      show (⋃ i, ((I.mapPieces G).annulus i).support) = _ from iUnion_congr (I.map_annulus_support G),
      show (⋃ i, ((I.mapPieces G).coupon i).support) = _ from iUnion_congr (I.map_coupon_support G)]
  rfl

private theorem disjoint_images {A B : Set Space} (hs : A ⊆ slab) (ht : B ⊆ slab)
    (h : Disjoint A B) : Disjoint (I.endpoint '' A) (I.endpoint '' B) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  exact disjoint_left.mp h hp (I.leftInvOn_endpoint.injOn (ht hq) (hs hp) he ▸ hq)

private theorem relative_interval {n : ℕ} (i : Fin n) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    I.endpoint '' standardInterval i z = standardInterval i z :=
  image_congr (s := standardInterval i z) (g := id) (fun p hp ↦ I.fixed 1 ⟨zero_le_one,le_rfl⟩ p (hp.2.2.symm ▸ hz)) |>.trans
    (image_id _)

private theorem map_collars (h : I.toAmbientIsotopy.Collared) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (∀ p : Space, p.2.2 ∈ Icc 0 δ →
        (p ∈ (I.mapPieces G).support ↔ ∃ i : Fin k, p ∈ standardInterval i p.2.2)) ∧
      ∀ p : Space, p.2.2 ∈ Icc (1-δ) 1 →
        (p ∈ (I.mapPieces G).support ↔ ∃ j : Fin l, p ∈ standardInterval j p.2.2) := by
  obtain ⟨ε,hε,hf⟩ := h
  obtain ⟨η,hη,hs,hlo,hhi⟩ := G.collars
  let δ := min η (ε/2)
  have hδ : 0 < δ := lt_min hη (half_pos hε)
  have h₁ : δ ≤ η := min_le_left ..
  have h₂ : δ < ε := (min_le_right ..).trans_lt (half_lt_self hε)
  have eq (p : Space) (hp : p ∈ slab) (he : I.endpoint p = p) :
      p ∈ (I.mapPieces G).support ↔ p ∈ G.support := by
    rw [mapPieces_support]
    refine ⟨?_,fun hs ↦ ⟨p,hs,he⟩⟩
    rintro ⟨q,hq,hqp⟩
    rwa [← I.leftInvOn_endpoint.injOn (G.in_slab q hq) hp (hqp.trans he.symm)]
  refine ⟨δ,hδ,h₁.trans_lt hs,fun p hp ↦ ?_,fun p hp ↦ ?_⟩
  · exact (eq p ⟨hp.1,by linarith [hp.2]⟩ (hf p (.inl (hp.2.trans_lt h₂)))).trans
      (hlo p ⟨hp.1,hp.2.trans h₁⟩)
  · exact (eq p ⟨by linarith [hp.1],hp.2⟩ (hf p (.inr (by linarith [hp.1])))).trans
      (hhi p ⟨by linarith [hp.1],hp.2⟩)

/-- Apply a collared ambient isotopy to a smooth ribbon surface, including its seams. -/
def mapSurface (h : I.toAmbientIsotopy.Collared) : RibbonSurface k l where
  toRibbonPieces := I.mapPieces G
  arity := G.arity
  ends := G.ends
  interval := G.interval
  ordered := G.ordered
  base_eq b e := by
    change Fin G.bands at b
    rw [show ((I.mapPieces G).band b).base e = I.endpoint '' (G.band b).base e from
      I.mapPatch_base _ (band_slab G b) e,G.base_eq]
    cases he : G.ends (b,e) with
    | input i => erw [he]; exact relative_interval I i 0 (.inl rfl)
    | output i => erw [he]; exact relative_interval I i 1 (.inr rfl)
    | coupon q d i => erw [he]; exact image_image I.endpoint (fun x ↦ (G.coupon q).param (x,d.coordinate)) _
  disjoint_bands := fun i j hn ↦ by
    change Disjoint ((I.mapPieces G).band i).support ((I.mapPieces G).band j).support
    erw [I.map_band_support G i,I.map_band_support G j]
    exact disjoint_images I (band_slab G i) (band_slab G j) (G.disjoint_bands hn)
  disjoint_annuli := fun i j hn ↦ by
    change Disjoint ((I.mapPieces G).annulus i).support ((I.mapPieces G).annulus j).support
    erw [I.map_annulus_support G i,I.map_annulus_support G j]
    exact disjoint_images I (annulus_slab G i) (annulus_slab G j) (G.disjoint_annuli hn)
  disjoint_coupons := fun i j hn ↦ by
    change Disjoint ((I.mapPieces G).coupon i).support ((I.mapPieces G).coupon j).support
    erw [I.map_coupon_support G i,I.map_coupon_support G j]
    exact disjoint_images I (coupon_slab G i) (coupon_slab G j) (G.disjoint_coupons hn)
  band_annulus := fun b a ↦ by
    erw [I.map_band_support G b,I.map_annulus_support G a]
    exact disjoint_images I (band_slab G b) (annulus_slab G a) (G.band_annulus b a)
  coupon_annulus := fun q a ↦ by
    erw [I.map_coupon_support G q,I.map_annulus_support G a]
    exact disjoint_images I (coupon_slab G q) (annulus_slab G a) (G.coupon_annulus q a)
  band_coupon b q p := by
    change Fin G.bands at b
    change Fin G.coupons at q
    erw [I.map_band_support G b,I.map_coupon_support G q,mem_inter_iff]
    have hb (e : Base) := I.mapPatch_base (G.band b).toSmoothPatch
      (fun x hx ↦ G.in_slab x (.inl (.inl (mem_iUnion.mpr ⟨b,hx⟩)))) e
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
      obtain rfl := I.leftInvOn_endpoint.injOn (G.in_slab y (.inr (mem_iUnion.mpr ⟨q,hy⟩)))
        (G.in_slab x (.inl (.inl (mem_iUnion.mpr ⟨b,hx⟩)))) he
      obtain ⟨e,d,i,hend,hmem⟩ := (G.band_coupon b q _).mp ⟨hx,hy⟩
      exact ⟨e,d,i,hend,(hb e).symm ▸ mem_image_of_mem _ hmem⟩
    · rintro ⟨e,d,i,hend,hmem⟩
      rw [show ((I.mapPieces G).band b).base e = _ from hb e] at hmem
      obtain ⟨x,hx,rfl⟩ := hmem
      obtain ⟨h₁,h₂⟩ := (G.band_coupon b q x).mpr ⟨e,d,i,hend,hx⟩
      exact ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
  in_slab p hp := by
    rw [mapPieces_support] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    exact I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ (G.in_slab x hx)
  smooth_seams p hp := by
    rw [mapPieces_support] at hp ⊢
    obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨U,g,hU,hm,hg,hd,hv⟩ := G.smooth_seams x hx
    exact I.exists_defining_function_image (fun q hq ↦ G.in_slab q hq) hx hU hm hg hd hv
  orientation := by
    obtain ⟨v,hv,hb,ha,hc,hf⟩ := G.orientation
    rw [mapPieces_support]
    refine ⟨I.mapField v,I.continuousOn_mapField (fun p hp ↦ G.in_slab p hp) hv,
      fun i ↦ I.mapPatch_positivelyOriented _ (band_slab G i) (hb i),
      fun i ↦ I.mapPatch_positivelyOriented _ (annulus_slab G i) (ha i),
      fun i ↦ I.mapPatch_positivelyOriented _ (coupon_slab G i) (hc i),?_⟩
    rintro _ ⟨x,hx,rfl⟩ hz
    have he : I.symm.endpoint (I.endpoint x) = I.endpoint x :=
      I.symm.fixed 1 ⟨zero_le_one,le_rfl⟩ _ hz
    rw [I.leftInvOn_endpoint (G.in_slab x hx)] at he
    rw [I.mapField_boundary h v hz,← he]
    exact hf x hx (he ▸ hz)
  collars := by exact map_collars I G h

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- The colors of all bands and coupons are carried along with the parametrized pieces. -/
def mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.toAmbientIsotopy.Collared) :
    ColoredRibbonSurface C s t where
  surface := I.mapSurface G.surface h
  bandColor := G.bandColor
  annulusColor := G.annulusColor
  input_colors := G.input_colors
  output_colors := G.output_colors
  couponColor := G.couponColor

/-- The geometric image construction provides the matching on the ordered attachment intervals. -/
theorem mapSurface_attachments (G : RibbonSurface k l) (h : I.toAmbientIsotopy.Collared) (q : Fin G.coupons)
    (e : Base) : (G.attachmentImages q e).map (I.endpoint '' ·) =
      (I.mapSurface G h).attachmentImages q e := by
  simp only [RibbonSurface.attachmentImages,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact image_image I.endpoint (fun x ↦ (G.coupon q).param (x,e.coordinate)) _

/-- Endpoint matching for a deformed graph, including directed annular boundary circles. -/
def matching_mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.toAmbientIsotopy.Collared) :
    ColoredMatching I.toAmbientIsotopy G (I.mapColoredSurface G h) where
  bands := Equiv.refl _
  annuli := Equiv.refl _
  coupons := Equiv.refl _
  band_surface b := I.image_orientedSupport
    (fun p hp ↦ G.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨b,hp⟩)))) (fun _ _ ↦ rfl)
  band_bases b := ⟨Equiv.refl _,rfl,fun e ↦
    SmoothPatch.image_base_of_endpoint (fun _ _ ↦ rfl) e⟩
  band_color _ := rfl
  annulus_surface a := I.image_orientedSupport
    (fun p hp ↦ G.surface.in_slab p (.inl (.inr (mem_iUnion.mpr ⟨a,hp⟩)))) (fun _ _ ↦ rfl)
  annulus_direction a := SmoothPatch.image_base_of_endpoint
    (Q := (I.mapPieces G.surface |>.annulus a).toSmoothPatch) (fun _ _ ↦ rfl) _
  annulus_color _ := rfl
  coupon_surface q := I.image_orientedSupport
    (fun p hp ↦ G.surface.in_slab p (.inr (mem_iUnion.mpr ⟨q,hp⟩))) (fun _ _ ↦ rfl)
  coupon_bases q e := SmoothPatch.image_base_of_endpoint (fun _ _ ↦ rfl) e
  coupon_attachments q e := I.mapSurface_attachments G.surface h q e
  coupon_boundary q e := by
    unfold RibbonSurface.couponBoundary
    apply congrArg List.ofFn
    funext i
    cases e <;> rfl
  coupon_color _ := HEq.rfl

theorem ambientIsotopic_mapColoredSurface (G : ColoredRibbonSurface C s t) (h : I.toAmbientIsotopy.Collared) :
    AmbientIsotopic G (I.mapColoredSurface G h) :=
  ⟨I.toAmbientIsotopy,⟨I.matching_mapColoredSurface G h⟩⟩


end

end Turaev94.RibbonGraphs.HeightShift.Deformation
