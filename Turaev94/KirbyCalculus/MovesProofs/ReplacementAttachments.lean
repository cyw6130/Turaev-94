/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Mathlib.Order.Preorder.Finite

/-!
# Coupon attachments under parametrized replacements

Each attachment is an entire band base. The image base identifies its
coupon and side, and injectivity of the target coupon chart recovers its
parameter interval. The strict order along the side fixes the slot number.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredReplacement

open CategoryTheory RibbonGraphs Set Function

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {G H : ColoredRibbonSurface C [] []} {f : Space → Space}
  (h : ColoredReplacement (fun x y ↦ y = f x) G H)

private theorem coord_mem (e : Base) : e.coordinate ∈ Icc (0:ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
private def slot (a : AttachmentInterval) := Icc a.left a.right
private theorem slot_sub (a : AttachmentInterval) : slot a ⊆ Icc 0 1 :=
  Icc_subset_Icc a.left_pos.le a.right_lt_one.le

private theorem base_image {A B : SmoothPatch}
    (patch : ∀ u ∈ unitSquare, B.param u = f (A.param u)) (e : Base) :
    f '' A.base e = B.base e := by
  rw [SmoothPatch.base,image_image,SmoothPatch.base]
  exact image_congr fun _ hx ↦ (patch _ ⟨hx,coord_mem e⟩).symm

private theorem slot_image (q : Fin G.surface.coupons) (e : Base) (a : AttachmentInterval) :
    f '' ((fun x ↦ (G.surface.coupon q).param (x,e.coordinate)) '' slot a) =
      (fun x ↦ (H.surface.coupon (h.coupons q)).param (x,e.coordinate)) '' slot a := by
  rw [image_image]
  exact image_congr fun _ hx ↦ (h.coupon_patch q _ ⟨slot_sub a hx,coord_mem e⟩).symm

private theorem exists_slot (q : Fin G.surface.coupons) (e : Base) (i : Fin (G.surface.arity q e)) :
    ∃ j : Fin (H.surface.arity (h.coupons q) e),
      slot (G.surface.interval q e i) = slot (H.surface.interval (h.coupons q) e j) := by
  let a := G.surface.interval q e i
  let q' := h.coupons q
  let u := G.surface.ends.symm (.coupon q e i)
  let b := h.bands u.1
  let patch (x : ℝ) := (H.surface.coupon q').param (x,e.coordinate)
  have before : (G.surface.band u.1).base u.2 = (fun x ↦ (G.surface.coupon q).param (x,e.coordinate)) '' slot a := by
    rw [G.surface.base_eq,Prod.mk.eta,G.surface.ends.apply_symm_apply]
    rfl
  have after : (H.surface.band b).base u.2 = patch '' slot a :=
    (base_image (h.band_patch u.1) u.2).symm.trans ((congrArg (f '' ·) before).trans (h.slot_image q e a))
  have ha : a.left ∈ slot a := ⟨le_rfl,a.lt.le⟩
  have hp : patch a.left ∈ (H.surface.band b).base u.2 := after ▸ mem_image_of_mem _ ha
  have hc : patch a.left ∈ (H.surface.coupon q').base e := ⟨_,slot_sub a ha,rfl⟩
  obtain ⟨d,s,j,port,hd⟩ := (H.surface.band_coupon b q' _).mp
    ⟨(H.surface.band b).base_subset_support _ hp,(H.surface.coupon q').base_subset_support _ hc⟩
  have de := (H.surface.band b).base_eq_of_mem hd hp
  subst d
  have base := H.surface.base_eq b u.2
  rw [port] at base
  have hs : patch a.left ∈ (H.surface.coupon q').base s := by
    obtain ⟨x,hx,ex⟩ := (base ▸ hd : _ ∈ (fun x ↦ (H.surface.coupon q').param (x,s.coordinate)) '' slot (H.surface.interval q' s j))
    exact ⟨_,slot_sub _ hx,ex⟩
  have se := (H.surface.coupon q').base_eq_of_mem hs hc
  subst s
  have inj : InjOn patch (Icc 0 1) := fun x hx y hy he ↦ congrArg Prod.fst
    ((H.surface.coupon q').embedding ⟨hx,coord_mem e⟩ ⟨hy,coord_mem e⟩ he)
  exact ⟨j,(inj.image_eq_image_iff (slot_sub _) (slot_sub _)).mp (after.symm.trans base)⟩

/-- A chartwise replacement transports the ordered list of geometric
attachment intervals on each coupon base. -/
theorem map_attachmentImages (q : Fin G.surface.coupons) (e : Base) :
    (G.surface.attachmentImages q e).map (f '' ·) = H.surface.attachmentImages (h.coupons q) e := by
  classical
  have n := congrArg List.length (h.coupon_boundary q e)
  simp only [RibbonSurface.couponBoundary,List.length_ofFn] at n
  choose j hj using h.exists_slot q e
  have bounds i : (G.surface.interval q e i).left = (H.surface.interval (h.coupons q) e (j i)).left ∧
      (G.surface.interval q e i).right = (H.surface.interval (h.coupons q) e (j i)).right :=
    (Icc_eq_Icc_iff (G.surface.interval q e i).lt.le).mp (hj i)
  have mono : StrictMono (fun i ↦ (j i).cast n.symm) := by
    intro i k lt
    change j i < j k
    have less := G.surface.ordered q e i k lt
    rw [(bounds i).2,(bounds k).1] at less
    by_contra! rev
    rcases rev.eq_or_lt with he | hi
    · rw [he] at less
      exact (H.surface.interval _ _ _).lt.asymm less
    · exact (H.surface.interval _ _ _).lt.asymm
        (less.trans ((H.surface.interval _ _ _).lt.trans (H.surface.ordered _ _ _ _ hi)))
  apply List.ext_getElem
  · simpa only [List.length_map,RibbonSurface.attachmentImages,List.length_ofFn] using n
  · intro k hk hl
    simp only [List.length_map,RibbonSurface.attachmentImages,List.length_ofFn] at hk hl
    let i : Fin (G.surface.arity q e) := ⟨k,hk⟩
    have jeq : j i = ⟨k,hl⟩ := Fin.ext (congrArg (fun z : Fin (G.surface.arity q e) ↦ z.val) (mono.apply_eq (x := i)))
    simp only [RibbonSurface.attachmentImages,List.getElem_map,List.getElem_ofFn]
    change f '' _ = _ '' slot (H.surface.interval (h.coupons q) e ⟨k,hl⟩)
    rw [← jeq,← hj i]
    exact h.slot_image q e _

end Turaev94.KirbyCalculus.ColoredReplacement
