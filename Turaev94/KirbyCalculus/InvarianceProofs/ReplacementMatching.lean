/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.TransportedBlackboard
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.List.OfFn
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Recovering ordered attachments under chartwise transport

The embedded base of each incident band singles out its exact interval in
the coupon chart. The disjoint coupon pieces and the injective rectangle chart
determine the coupon and the side. The intervals are strictly ordered, so a
chartwise transport matches their lists, including repeated colors.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function

private theorem base_level (e : Base) : e.coordinate ∈ Icc (0 : ℝ) 1 := by
  cases e <;> norm_num [Base.coordinate]

private theorem coord_injective : Injective Base.coordinate := by
  intro e d eq
  cases e <;> cases d <;> simp_all [Base.coordinate]

private def intervalSet (v : AttachmentInterval) := Icc v.left v.right

private theorem interval_subset (v : AttachmentInterval) : intervalSet v ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc v.left_pos.le v.right_lt_one.le

private theorem patch_base {A B : SmoothPatch} {f : Space → Space}
    (eq : EqOn B.param (f ∘ A.param) unitSquare) (e : Base) :
    f '' A.base e = B.base e := by
  rw [SmoothPatch.base,image_image]
  exact image_congr (fun s hs ↦ (eq ⟨hs,base_level e⟩).symm)

private def intervalImage (B : Coupon) (e : Base) (v : AttachmentInterval) :=
  (fun s ↦ B.param (s,e.coordinate)) '' intervalSet v

private theorem intervalImage_transport {A B : Coupon} {f : Space → Space}
    (he : EqOn B.param (f ∘ A.param) unitSquare) (e : Base) (v : AttachmentInterval) :
    f '' intervalImage A e v = intervalImage B e v := by
  unfold intervalImage
  rw [image_image]
  exact image_congr fun s hs ↦ (he ⟨interval_subset v hs,base_level e⟩).symm

private theorem intervalImage_subset (A : Coupon) (e : Base) (v : AttachmentInterval) :
    intervalImage A e v ⊆ A.support := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨_,⟨interval_subset v hs,base_level e⟩,rfl⟩

private theorem eq_interval_of_image {S : RibbonSurface 0 0} {q q' : Fin S.coupons} {e d : Base}
    {v w : AttachmentInterval} (he : intervalImage (S.coupon q) e v = intervalImage (S.coupon q') d w) :
    q' = q ∧ d = e ∧ v.left = w.left ∧ v.right = w.right := by
  have start : (S.coupon q).param (v.left,e.coordinate) ∈ intervalImage (S.coupon q) e v :=
    ⟨_,⟨le_rfl,v.lt.le⟩,rfl⟩
  have hit := he ▸ start
  have same : q' = q := by
    by_contra no
    exact disjoint_left.mp (S.disjoint_coupons no) (intervalImage_subset _ _ _ hit) (intervalImage_subset _ _ _ start)
  subst q'
  obtain ⟨s,hs,eq⟩ := hit
  have coords := (S.coupon q).embedding ⟨interval_subset w hs,base_level d⟩
    ⟨interval_subset v ⟨le_rfl,v.lt.le⟩,base_level e⟩ eq
  have sides := coord_injective (congrArg Prod.snd coords)
  subst d
  have inj : InjOn (fun s ↦ (S.coupon q).param (s,e.coordinate)) (Icc 0 1) :=
    fun _ hs _ ht h ↦ congrArg Prod.fst ((S.coupon q).embedding ⟨hs,base_level e⟩ ⟨ht,base_level e⟩ h)
  exact ⟨rfl,rfl,(Icc_eq_Icc_iff v.lt.le).mp ((inj.image_eq_image_iff (interval_subset v) (interval_subset w)).mp he)⟩

namespace ColoredReplacement

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {G H : ColoredRibbonSurface C [] []}
  {f : Space → Space} (T : ColoredReplacement (fun x y ↦ y = f x) G H)

private theorem interval_target (q : Fin G.surface.coupons) (e : Base) (i : Fin (G.surface.arity q e)) :
    ∃ j : Fin (H.surface.arity (T.coupons q) e),
      (G.surface.interval q e i).left = (H.surface.interval (T.coupons q) e j).left ∧
      (G.surface.interval q e i).right = (H.surface.interval (T.coupons q) e j).right := by
  obtain ⟨⟨b,side⟩,hs⟩ := G.surface.ends.surjective (.coupon q e i)
  have a := G.surface.base_eq b side
  rw [hs] at a
  have c := (intervalImage_transport (A := G.surface.coupon q) (fun _ hu ↦ T.coupon_patch q _ hu) e (G.surface.interval q e i)).symm
  change intervalImage (H.surface.coupon (T.coupons q)) e (G.surface.interval q e i) = _ at c
  have same : intervalImage (H.surface.coupon (T.coupons q)) e (G.surface.interval q e i) =
      (H.surface.band (T.bands b)).base side := c.trans ((congrArg (f '' ·) a.symm).trans
        (patch_base (fun _ hu ↦ T.band_patch b _ hu) side))
  rw [H.surface.base_eq] at same
  cases he : H.surface.ends (T.bands b,side) with
  | input j => exact Fin.elim0 j
  | output j => exact Fin.elim0 j
  | coupon q' d j =>
    rw [he] at same
    obtain ⟨hq,hd,bounds⟩ := eq_interval_of_image (S := H.surface) (v := G.surface.interval q e i)
      (w := H.surface.interval q' d j) same
    subst q'; subst d
    exact ⟨j,bounds⟩

/-- Chartwise replacement preserves the complete ordered list of embedded
attachment intervals at either side of each coupon. -/
theorem attachmentImages (q : Fin G.surface.coupons) (e : Base) :
    (G.surface.attachmentImages q e).map (f '' ·) = H.surface.attachmentImages (T.coupons q) e := by
  have n : G.surface.arity q e = H.surface.arity (T.coupons q) e := by
    simpa [RibbonSurface.couponBoundary] using congrArg List.length (T.coupon_boundary q e)
  choose j left right using T.interval_target q e
  have mono : StrictMono j := by
    intro a b hab
    have ord := G.surface.ordered q e a b hab
    rw [right,left] at ord
    rcases lt_trichotomy (j a) (j b) with h|h|h
    · exact h
    · rw [h] at ord
      exact (lt_asymm (H.surface.interval _ _ _).lt ord).elim
    · exact (lt_asymm (H.surface.interval _ _ _).lt
        (ord.trans ((H.surface.interval _ _ _).lt.trans (H.surface.ordered _ e _ _ h)))).elim
  have same (i) : j i = Fin.cast n i := by
    have he := (Fin.strictMono_castLE n.ge |>.comp mono).eq_id
    have hi := congrArg (fun z : Fin (G.surface.arity q e) ↦ z.val) (congrFun he i)
    exact Fin.ext hi
  unfold RibbonSurface.attachmentImages
  rw [List.map_ofFn,List.ofFn_congr n]
  apply congrArg List.ofFn
  funext i
  let a := Fin.cast n.symm i
  have ji : j a = i := by simpa [a] using same a
  change f '' intervalImage (G.surface.coupon q) e (G.surface.interval q e a) = _
  rw [intervalImage_transport (B := H.surface.coupon (T.coupons q)) (fun _ hu ↦ T.coupon_patch q _ hu)]
  unfold intervalImage intervalSet
  rw [left a,right a,ji]

/-- An exact chartwise replacement by a slab isotopy matches the colored
ribbon surfaces in the sense of ambient isotopy. -/
theorem nonempty_coloredMatching (I : AmbientIsotopy) (T : ColoredReplacement (fun x y ↦ y = I.endpoint x) G H) :
    Nonempty (ColoredMatching I G H) := by
  exact ⟨{
    bands := T.bands
    annuli := T.annuli
    coupons := T.coupons
    band_surface b := orientedSupport_eq_of_transported_patch I
      (fun _ hp ↦ G.surface.in_slab _ (G.surface.band_subset b hp)) (fun _ hp ↦ T.band_patch b _ hp)
    band_bases b := ⟨Equiv.refl _,T.band_direction b,fun d ↦ patch_base (fun _ hp ↦ T.band_patch b _ hp) d⟩
    band_color := T.band_color
    annulus_surface a := orientedSupport_eq_of_transported_patch I
      (fun _ hp ↦ G.surface.in_slab _ (G.surface.annulus_subset a hp)) (fun _ hp ↦ T.annulus_patch a _ hp)
    annulus_direction a := by
      unfold Annulus.directedBoundary
      rw [← T.annulus_direction a]
      exact patch_base (fun _ hp ↦ T.annulus_patch a _ hp) _
    annulus_color := T.annulus_color
    coupon_surface q := orientedSupport_eq_of_transported_patch I
      (fun _ hp ↦ G.surface.in_slab _ (G.surface.coupon_subset q hp)) (fun _ hp ↦ T.coupon_patch q _ hp)
    coupon_bases q e := patch_base (fun _ hp ↦ T.coupon_patch q _ hp) e
    coupon_attachments := T.attachmentImages
    coupon_boundary := T.coupon_boundary
    coupon_color := T.coupon_color }⟩

end ColoredReplacement

end Turaev94.KirbyCalculus
