/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCouponBundle
public import Turaev94.RibbonGraphs.CategoryProofs.ChainCompression

/-!
# Transport of an attached input twist

Apply a collared ambient motion to a stack whose bottom diagram is a
vertical band. If the motion gives a helicoid on this band and is stationary
on the entire upper diagram, the image stack has precisely that helicoid
as its first factor. Ordered coupon attachments and morphism labels follow
the original stack.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open Set CategoryTheory

noncomputable section

private theorem compressed_slab {P : SmoothPatch} (hs : P.support ⊆ slab) (a : ℝ) (ha : a = 0 ∨ a = 1/2) :
    (P.compress a).support ⊆ slab := by
  rw [SmoothPatch.compress_support]
  rintro _ ⟨x,hx,rfl⟩
  have hp := hs hx
  change a + x.2.2/2 ∈ Icc 0 1
  cases ha with
  | inl h => rw [h]; constructor <;> linarith [hp.1,hp.2]
  | inr h => rw [h]; constructor <;> linarith [hp.1,hp.2]

theorem compressed_orientation {P Q : SmoothPatch} {a : ℝ} {I : AmbientIsotopy}
    (hs : P.support ⊆ slab) (ha : a = 0 ∨ a = 1/2)
    (h : ∀ p ∈ unitSquare, I.endpoint (compressHeight a (P.param p)) = compressHeight a (Q.param p)) :
    I.tangentEndpoint '' (compressTangent a '' P.orientedSupport) = compressTangent a '' Q.orientedSupport := by
  rw [← P.compress_orientedSupport,← Q.compress_orientedSupport]
  exact I.image_orientedSupport (compressed_slab hs a ha) h

private theorem compressed_side {B D : Band} {a : ℝ} {I : AmbientIsotopy} (hdir : B.start = D.start)
    (h : ∀ p ∈ unitSquare, I.endpoint (compressHeight a (B.param p)) = compressHeight a (D.param p)) :
    I.endpoint '' (compressHeight a '' B.directedSide) = compressHeight a '' D.directedSide := by
  simp only [Band.directedSide,hdir,image_image]
  apply image_congr
  intro t ht
  apply h
  exact ⟨by split <;> norm_num,ht⟩

private theorem compressed_support {P Q : SmoothPatch} {a : ℝ} {I : AmbientIsotopy}
    (h : ∀ p ∈ unitSquare, I.endpoint (compressHeight a (P.param p)) = compressHeight a (Q.param p)) :
    I.endpoint '' (compressHeight a '' P.support) = compressHeight a '' Q.support := by
  unfold SmoothPatch.support
  rw [image_image,image_image,image_image]
  exact image_congr h

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

private theorem map_band_direction (I : AmbientIsotopy) (K : ColoredRibbonSurface C s t) (hc : I.Collared)
    (b : Fin K.surface.bands) : ((I.mapColoredSurface K hc).surface.band b).directedSide =
      I.endpoint '' (K.surface.band b).directedSide := by
  simp only [Band.directedSide,image_image]
  rfl

private theorem band_slab (K : ColoredRibbonSurface C s t) (b : Fin K.surface.bands) :
    (K.surface.band b).support ⊆ slab := fun x hx ↦ K.surface.in_slab x (.inl (.inl (mem_iUnion.mpr ⟨b,hx⟩)))

private theorem coupon_slab (K : ColoredRibbonSurface C s t) (q : Fin K.surface.coupons) :
    (K.surface.coupon q).support ⊆ slab := fun x hx ↦ K.surface.in_slab x (.inr (mem_iUnion.mpr ⟨q,hx⟩))

private theorem fixed_coupon {r : List (SignedColor C)} {H : ColoredRibbonSurface C s t}
    {K : ColoredRibbonSurface C r t} (I : AmbientIsotopy) (hi : I.Collared)
    (fixed : ∀ p ∈ H.surface.support, I.endpoint (compressHeight (1/2) p) = compressHeight (1/2) p)
    {q : Fin H.surface.coupons} {j : Fin K.surface.coupons} (h : CompressedCoupon H K (1/2) q j) :
    CompressedCoupon H (I.mapColoredSurface K hi) (1/2) q j := by
  let m := I.matching_mapColoredSurface K hi
  have point (p) (hp : p ∈ (H.surface.coupon q).support) := fixed p (.inr (mem_iUnion.mpr ⟨q,hp⟩))
  have set_fixed (A : Set Space) (ha : A ⊆ (H.surface.coupon q).support) :
      I.endpoint '' (compressHeight (1/2) '' A) = compressHeight (1/2) '' A := by
    rw [image_image]
    exact image_congr (fun x hx ↦ point x (ha hx))
  refine {orientation := ?_,bases := ?_,attachments := ?_,boundary := ?_,color := ?_}
  · have eq := compressed_orientation (I := I) (coupon_slab H q) (.inr rfl)
        (Q := (H.surface.coupon q).toSmoothPatch) (fun p hp ↦ point _ ⟨p,hp,rfl⟩)
    exact eq.symm.trans ((congrArg (I.tangentEndpoint '' ·) h.orientation).trans (m.coupon_surface j))
  · intro e
    exact (set_fixed _ ((H.surface.coupon q).base_subset_support e)).symm.trans
      ((congrArg (I.endpoint '' ·) (h.bases e)).trans (m.coupon_bases j e))
  · intro e
    change _ = (I.mapSurface K.surface hi).attachmentImages j e
    rw [← I.mapSurface_attachments,← h.attachments,List.map_map]
    apply List.map_congr_left
    intro A hA
    apply (set_fixed A _).symm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    rintro _ ⟨x,hx,rfl⟩
    exact (H.surface.coupon q).base_subset_support e ⟨x,
      ⟨(H.surface.interval q e i).left_pos.le.trans hx.1,
        hx.2.trans (H.surface.interval q e i).right_lt_one.le⟩,rfl⟩
  · exact fun e ↦ (h.boundary e).trans (m.coupon_boundary j e)
  · exact h.color.trans (m.coupon_color j)

/-- Rotating a vertical input band while fixing the upper graph transports
the stacked representative, including all of the glued bands and coupon data. -/
theorem nonempty_stacked_inputBundle (n : ℤ) (s : List (SignedColor C)) (H : ColoredRibbonSurface C s t)
    (K : ColoredRibbonSurface C s t) (S : StackedRepresentative (verticalTangle s).val H K)
    (I : AmbientIsotopy) (hc : I.Collared) (empty : H.surface.annuli = 0)
    (lo : ∀ (i : Fin s.length) p, p ∈ unitSquare → I.endpoint (compressHeight 0 (rectangleParam i p)) =
      compressHeight 0 (((bundle n s).val.surface.band i).param p))
    (fixed : ∀ p ∈ H.surface.support, I.endpoint (compressHeight (1/2) p) = compressHeight (1/2) p) :
    Nonempty (StackedRepresentative (bundle n s).val H (I.mapColoredSurface K hc)) := by
  constructor
  let G := (verticalTangle s).val
  let T := (bundle n s).val
  let m := I.matching_mapColoredSurface K hc
  have patch (b : StackBand G.surface H.surface) (p) (hp : p ∈ unitSquare) :
      I.endpoint (compressHeight (stackBandData G H b).1 ((stackBandData G H b).2.1.param p)) =
        compressHeight (stackBandData T H b).1 ((stackBandData T H b).2.1.param p) := by
    cases b with
    | inl i => exact lo i p hp
    | inr i => exact fixed _ (.inl (.inl (mem_iUnion.mpr ⟨i,⟨p,hp,rfl⟩⟩)))
  have orient (A : JoinedBand G.surface H.surface) :
      I.tangentEndpoint '' joinedOrientation G H A = joinedOrientation T H A := by
    unfold joinedOrientation
    rw [image_iUnion]
    apply iUnion_congr
    rintro ⟨i,hi⟩
    cases i with
    | inl i => exact compressed_orientation (band_slab G i) (.inl rfl) (patch (.inl i))
    | inr i => exact compressed_orientation (band_slab H i) (.inr rfl) (patch (.inr i))
  have side (A : JoinedBand G.surface H.surface) :
      I.endpoint '' joinedSide G H A = joinedSide T H A := by
    unfold joinedSide
    rw [image_iUnion]
    apply iUnion_congr
    rintro ⟨i,hi⟩
    cases i with
    | inl i =>
      exact compressed_side (B := G.surface.band i) (D := T.surface.band i) rfl (patch (.inl i))
    | inr i => exact compressed_side (B := H.surface.band i) (D := H.surface.band i) rfl (patch (.inr i))
  have colors (A : JoinedBand G.surface H.surface) {V : C} (h : carriesColor G H A V) :
      carriesColor T H A V := by
    rintro (i|i) e
    · exact h (.inl i) e
    · exact h (.inr i) e
  have closed (A : JoinedBand T.surface H.surface) : A.IsClosed T.surface H.surface ↔ A.IsClosed G.surface H.surface := by
    have eq (b : StackBand G.surface H.surface) (e : Base) : baseJoined T.surface H.surface b e ↔
        baseJoined G.surface H.surface b e := by cases b <;> cases e <;> rfl
    exact ⟨fun h b hb e ↦ (eq b e).mp (h b hb e),fun h b hb e ↦ (eq b e).mpr (h b hb e)⟩
  let op := Equiv.subtypeEquivRight fun A ↦ not_congr (closed A)
  let cl := Equiv.subtypeEquivRight closed
  refine {
    bands := op.trans S.bands
    annuli := (Equiv.sumCongr (Equiv.refl _) cl).trans S.annuli
    coupons := S.coupons
    support := ?_
    band_orientation := fun A ↦ (m.band_surface (S.bands (op A))).symm.trans
      ((congrArg (I.tangentEndpoint '' ·) (S.band_orientation (op A))).trans (orient A.val))
    band_direction := fun A ↦ (map_band_direction I K hc _).trans
      ((congrArg (I.endpoint '' ·) (S.band_direction (op A))).trans (side A.val))
    band_color := fun A ↦ colors _ (S.band_color (op A))
    joined_annulus_orientation := fun A ↦ (m.annulus_surface _).symm.trans
      ((congrArg (I.tangentEndpoint '' ·) (S.joined_annulus_orientation (cl A))).trans (orient A.val))
    joined_annulus_direction := fun A ↦ (m.annulus_direction _).symm.trans
      ((congrArg (I.endpoint '' ·) (S.joined_annulus_direction (cl A))).trans (side A.val))
    joined_annulus_color := fun A ↦ colors _ (S.joined_annulus_color (cl A))
    lower_annulus := fun i ↦ i.elim0
    upper_annulus := fun i ↦ (i.cast empty).elim0
    lower_coupon := fun i ↦ i.elim0
    upper_coupon := fun q ↦ fixed_coupon I hc fixed (S.upper_coupon q)}
  change (I.mapPieces K.surface).support = _
  rw [I.mapPieces_support,S.support,stackedSupport,image_union,stackedSupport]
  refine congrArg₂ (fun A B : Set Space ↦ A ∪ B) ?_ ?_
  · have plain : G.surface.support = ⋃ i : Fin s.length, (G.surface.band i).support := by
      simp [G,RibbonPieces.support,verticalTangle,verticalSurface,verticalPieces]
    have turns : T.surface.support = ⋃ i : Fin s.length, (T.surface.band i).support := by
      change (_ ∪ ⋃ j : Fin 0, _) ∪ (⋃ j : Fin 0, _) = _
      simp
      rfl
    rw [plain,turns,image_iUnion,image_iUnion,image_iUnion]
    exact iUnion_congr (fun i ↦ compressed_support (P := (G.surface.band i).toSmoothPatch)
      (Q := (T.surface.band i).toSmoothPatch) (lo i))
  · rw [image_image]
    exact image_congr fixed

end

end Turaev94.RibbonGraphs.CouponBelt
