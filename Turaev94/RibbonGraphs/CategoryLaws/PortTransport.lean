/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.Elementary

/-!
# Transport of directed band bases under an ambient isotopy

The fixed boundary intervals and the transported ordered coupon intervals
identify ports. The signed colors determine which matched end is the start.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

variable {C : Type*}

private def downWhenAway {ar : Fin c → Base → ℕ} : Port k l c ar → Bool
  | .output _ | .coupon _ .bottom _ => true
  | .input _ | .coupon _ .top _ => false

private theorem start_iff (G : RibbonSurface k l) (colors : Fin G.bands → C)
    (p : Port k l G.coupons G.arity) :
    (G.band (G.ends.symm p).1).start = (G.ends.symm p).2 ↔
      strandStart (G.signedColor colors p) = (if downWhenAway p then Base.top else .bottom) := by
  cases p with
  | input _ | output _ =>
    simp only [RibbonSurface.signedColor, downWhenAway]
    split <;> simp_all [strandStart]
  | coupon _ side _ =>
    cases side <;> simp only [RibbonSurface.signedColor, downWhenAway] <;>
      split <;> simp_all [strandStart]

private def portInterval (G : RibbonSurface k l) (p : Port k l G.coupons G.arity) : Set Space :=
  (G.band (G.ends.symm p).1).base (G.ends.symm p).2

private theorem portInterval_eq (G : RibbonSurface k l) (p : Port k l G.coupons G.arity) :
    portInterval G p = match p with
      | .input i => standardInterval i 0
      | .output j => standardInterval j 1
      | .coupon q e i => (fun x ↦ (G.coupon q).param (x,e.coordinate)) ''
          Icc (G.interval q e i).left (G.interval q e i).right := by
  rw [portInterval, G.base_eq, Prod.mk.eta, G.ends.apply_symm_apply]
  cases p <;> rfl

variable [Category* C] [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)}

private theorem exists_matching_port (I : AmbientIsotopy) (G H : ColoredRibbonSurface C s t)
    (coupons : Fin G.surface.coupons ≃ Fin H.surface.coupons)
    (attachments : ∀ q e, (G.surface.attachmentImages q e).map (I.endpoint '' ·) = H.surface.attachmentImages (coupons q) e)
    (boundary : ∀ q e, G.surface.couponBoundary G.bandColor q e =
      H.surface.couponBoundary H.bandColor (coupons q) e)
    (p : Port s.length t.length G.surface.coupons G.surface.arity) :
    ∃ p' : Port s.length t.length H.surface.coupons H.surface.arity,
      I.endpoint '' portInterval G.surface p = portInterval H.surface p' ∧
      G.surface.signedColor G.bandColor p = H.surface.signedColor H.bandColor p' ∧
      downWhenAway p = downWhenAway p' := by
  cases p with
  | input i =>
    exact ⟨.input i, by
      simp only [portInterval_eq]
      exact (image_congr (fun (p : Space) (hp : p ∈ standardInterval i 0) ↦
        I.fixed 1 ⟨zero_le_one,le_rfl⟩ p (Or.inl hp.2.2))).trans (image_id' _),
      (G.input_colors i).trans (H.input_colors i).symm, rfl⟩
  | output i =>
    exact ⟨.output i, by
      simp only [portInterval_eq]
      exact (image_congr (fun (p : Space) (hp : p ∈ standardInterval i 1) ↦
        I.fixed 1 ⟨zero_le_one,le_rfl⟩ p (Or.inr hp.2.2))).trans (image_id' _),
      (G.output_colors i).trans (H.output_colors i).symm, rfl⟩
  | coupon q e i =>
    have h := attachments q e
    have n := congrArg List.length h
    simp only [List.length_map, RibbonSurface.attachmentImages, List.length_ofFn] at n
    refine ⟨.coupon (coupons q) e (i.cast n), ?_, ?_, by cases e <;> rfl⟩
    · simp only [portInterval_eq]
      have he := List.getElem_of_eq h (i := i.val) (by simp [RibbonSurface.attachmentImages])
      simp only [List.getElem_map, RibbonSurface.attachmentImages, List.getElem_ofFn] at he
      exact he
    · have he := List.getElem_of_eq (boundary q e) (i := i.val)
          (by simp [RibbonSurface.couponBoundary])
      simp only [RibbonSurface.couponBoundary, List.getElem_ofFn] at he
      exact he

/-- Matching supports, coupon intervals and signed colors identify both bases of a band,
with the starting base sent to the starting base. -/
theorem AmbientIsotopy.image_band_bases_of_support (I : AmbientIsotopy) (G H : ColoredRibbonSurface C s t)
    (coupons : Fin G.surface.coupons ≃ Fin H.surface.coupons)
    (attachments : ∀ q e, (G.surface.attachmentImages q e).map (I.endpoint '' ·) = H.surface.attachmentImages (coupons q) e)
    (boundary : ∀ q e, G.surface.couponBoundary G.bandColor q e =
      H.surface.couponBoundary H.bandColor (coupons q) e)
    (b : Fin G.surface.bands) (c : Fin H.surface.bands)
    (hs : I.endpoint '' (G.surface.band b).support = (H.surface.band c).support) :
    ∃ e : Base ≃ Base, e (G.surface.band b).start = (H.surface.band c).start ∧
      ∀ d, I.endpoint '' (G.surface.band b).base d = (H.surface.band c).base (e d) := by
  have matchBase (d : Base) : ∃ d', I.endpoint '' (G.surface.band b).base d = (H.surface.band c).base d' ∧
      ((G.surface.band b).start = d ↔ (H.surface.band c).start = d') := by
    let p := G.surface.ends (b,d)
    obtain ⟨p', hi, hcol, hsign⟩ := exists_matching_port I G H coupons attachments boundary p
    have hdir := (start_iff G.surface G.bandColor p).trans <| by
      rw [hcol, hsign, ← start_iff]
    simp only [portInterval, p, Equiv.symm_apply_apply] at hi
    simp only [p, Equiv.symm_apply_apply] at hdir
    let x := (G.surface.band b).param (0,d.coordinate)
    have hx : x ∈ (G.surface.band b).base d := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hx' := mem_image_of_mem I.endpoint hx
    have h1 := mem_image_of_mem I.endpoint ((G.surface.band b).base_subset_support d hx)
    rw [hs] at h1
    rw [hi] at hx'
    have h2 := (H.surface.band _).base_subset_support _ hx'
    have hc : c = (H.surface.ends.symm p').1 := by
      by_contra ne
      exact disjoint_left.mp (H.surface.disjoint_bands ne) h1 h2
    subst c
    exact ⟨_, hi, hdir⟩
  let e := Equiv.swap (G.surface.band b).start (H.surface.band c).start
  refine ⟨e, Equiv.swap_apply_left .., fun d ↦ ?_⟩
  obtain ⟨d', hd, hs'⟩ := matchBase d
  suffices e d = d' by rwa [this]
  generalize ha : (G.surface.band b).start = a at hs' ⊢
  generalize hb : (H.surface.band c).start = a' at hs' ⊢
  dsimp only [e]
  rw [ha,hb]
  cases a <;> cases a' <;> cases d <;> cases d' <;> first | rfl | simp_all

end Turaev94.RibbonGraphs
