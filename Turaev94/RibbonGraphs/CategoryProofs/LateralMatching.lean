/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Turaev94.RibbonGraphs.CategoryProofs.ShearTransport
import Turaev94.RibbonGraphs.CategoryProofs.LateralMotion

/-!
# Uniqueness of a juxtaposition of two representatives

An ambient motion between placements carries the two sets of marked pieces
independently. The ordered attachment intervals keep their positions in each
coupon boundary list.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory MonoidalCategory
open scoped ContDiff Topology

private theorem transport_patch (I : AmbientIsotopy) {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (P A B : SmoothPatch) (hA : EqOn A.param (lateralShift a ∘ P.param) unitSquare)
    (hB : EqOn B.param (lateralShift b ∘ P.param) unitSquare)
    (h : ∀ x ∈ P.support, I.endpoint ∘ lateralShift a =ᶠ[𝓝 x] lateralShift b) :
    I.tangentEndpoint '' A.orientedSupport = B.orientedSupport ∧
      ∀ e, I.endpoint '' A.base e = B.base e := by
  have h₁ : EqOn A.param (P.shear ha).param unitSquare := hA
  have h₂ : EqOn B.param (P.shear hb).param unitSquare := hB
  constructor
  · rw [SmoothPatch.orientedSupport_eq_of_eqOn h₁, SmoothPatch.orientedSupport_eq_of_eqOn h₂,
      P.shear_orientedSupport ha, P.shear_orientedSupport hb]
    exact I.image_lateralTangent ha hb P h
  · intro e
    rw [SmoothPatch.base_eq_of_eqOn h₁, SmoothPatch.base_eq_of_eqOn h₂, P.shear_base, P.shear_base]
    exact I.image_lateralShift fun x hx ↦ h x (P.base_subset_support e hx)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t u v w : List (SignedColor C)}

section

variable {G : ColoredRibbonSurface C r s} {L M : ColoredRibbonSurface C v w}
  {a b : ℝ → ℝ} {iB iA iC jB jA jC}
  (A : LateralInclusion G L a iB iA iC) (B : LateralInclusion G M b jB jA jC)
  (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (I : AmbientIsotopy)
  (h : ∀ x ∈ G.surface.support, I.endpoint ∘ lateralShift a =ᶠ[𝓝 x] lateralShift b)

include A B ha hb h

private theorem transport_band (i : Fin G.surface.bands) :
    I.tangentEndpoint '' (L.surface.band (iB i)).orientedSupport =
      (M.surface.band (jB i)).orientedSupport ∧
    (∃ e : Base ≃ Base, e (L.surface.band (iB i)).start = (M.surface.band (jB i)).start ∧
      ∀ d, I.endpoint '' (L.surface.band (iB i)).base d = (M.surface.band (jB i)).base (e d)) ∧
    L.bandColor (iB i) = M.bandColor (jB i) := by
  obtain ⟨hs, he⟩ := transport_patch I ha hb _ _ _ (A.band i) (B.band i)
    (fun x hx ↦ h x (G.surface.band_subset i hx))
  exact ⟨hs, ⟨Equiv.refl _, (A.start i).trans (B.start i).symm, he⟩,
    (A.band_color i).trans (B.band_color i).symm⟩

private theorem transport_annulus (i : Fin G.surface.annuli) :
    I.tangentEndpoint '' (L.surface.annulus (iA i)).orientedSupport =
      (M.surface.annulus (jA i)).orientedSupport ∧
    I.endpoint '' (L.surface.annulus (iA i)).directedBoundary =
      (M.surface.annulus (jA i)).directedBoundary ∧
    L.annulusColor (iA i) = M.annulusColor (jA i) := by
  obtain ⟨hs, he⟩ := transport_patch I ha hb _ _ _ (A.annulus i) (B.annulus i)
    (fun x hx ↦ h x (G.surface.annulus_subset i hx))
  refine ⟨hs, ?_, (A.annulus_color i).trans (B.annulus_color i).symm⟩
  rw [Annulus.directedBoundary, Annulus.directedBoundary, A.direction, B.direction]
  exact he _

private theorem transport_coupon (q : Fin G.surface.coupons) :
    I.tangentEndpoint '' (L.surface.coupon (iC q)).orientedSupport =
      (M.surface.coupon (jC q)).orientedSupport ∧
    (∀ e, I.endpoint '' (L.surface.coupon (iC q)).base e = (M.surface.coupon (jC q)).base e) ∧
    (∀ e, (L.surface.attachmentImages (iC q) e).map (I.endpoint '' ·) =
      M.surface.attachmentImages (jC q) e) ∧
    (∀ e, L.surface.couponBoundary L.bandColor (iC q) e =
      M.surface.couponBoundary M.bandColor (jC q) e) ∧ HEq (L.couponColor (iC q)) (M.couponColor (jC q)) := by
  obtain ⟨hs, he⟩ := transport_patch I ha hb _ _ _ (A.coupon q) (B.coupon q)
    (fun x hx ↦ h x (G.surface.coupon_subset q hx))
  refine ⟨hs, he, ?_, fun e ↦ (A.boundary q e).symm.trans (B.boundary q e),
    (A.color q).symm.trans (B.color q)⟩
  intro e
  rw [← A.attachments, ← B.attachments, List.map_map]
  apply List.map_congr_left
  intro E hE
  apply I.image_lateralShift
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hE
  rintro x ⟨z,hz,rfl⟩
  exact h _ (G.surface.coupon_subset q ((G.surface.coupon q).base_subset_support e
    ⟨z, ⟨(G.surface.interval q e i).left_pos.le.trans hz.1,
      hz.2.trans (G.surface.interval q e i).right_lt_one.le⟩, rfl⟩))

end

variable {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C t u}
  {L M : ColoredRibbonSurface C (r ++ t) (s ++ u)}

theorem Juxtaposition.ambientIsotopic (P : Juxtaposition G H L) (Q : Juxtaposition G H M) :
    AmbientIsotopic L M := by
  obtain ⟨I,hl,hr⟩ := P.placement.exists_ambientIsotopy Q.placement
  have band (i : Fin L.surface.bands) :
      let j := Q.bands (P.bands.symm i)
      I.tangentEndpoint '' (L.surface.band i).orientedSupport = (M.surface.band j).orientedSupport ∧
      (∃ e : Base ≃ Base, e (L.surface.band i).start = (M.surface.band j).start ∧
        ∀ d, I.endpoint '' (L.surface.band i).base d = (M.surface.band j).base (e d)) ∧
      L.bandColor i = M.bandColor j := by
    obtain ⟨(i|i), rfl⟩ := P.bands.surjective i <;> dsimp only <;> rw [Equiv.symm_apply_apply]
    · exact transport_band P.left Q.left P.placement.left_smooth Q.placement.left_smooth I hl i
    · exact transport_band P.right Q.right P.placement.right_smooth Q.placement.right_smooth I hr i
  have annulus (i : Fin L.surface.annuli) :
      let j := Q.annuli (P.annuli.symm i)
      I.tangentEndpoint '' (L.surface.annulus i).orientedSupport = (M.surface.annulus j).orientedSupport ∧
      I.endpoint '' (L.surface.annulus i).directedBoundary = (M.surface.annulus j).directedBoundary ∧
      L.annulusColor i = M.annulusColor j := by
    obtain ⟨(i|i), rfl⟩ := P.annuli.surjective i <;> dsimp only <;> rw [Equiv.symm_apply_apply]
    · exact transport_annulus P.left Q.left P.placement.left_smooth Q.placement.left_smooth I hl i
    · exact transport_annulus P.right Q.right P.placement.right_smooth Q.placement.right_smooth I hr i
  have coupon (q : Fin L.surface.coupons) :
      let j := Q.coupons (P.coupons.symm q)
      I.tangentEndpoint '' (L.surface.coupon q).orientedSupport = (M.surface.coupon j).orientedSupport ∧
      (∀ e, I.endpoint '' (L.surface.coupon q).base e = (M.surface.coupon j).base e) ∧
      (∀ e, (L.surface.attachmentImages q e).map (I.endpoint '' ·) = M.surface.attachmentImages j e) ∧
      (∀ e, L.surface.couponBoundary L.bandColor q e = M.surface.couponBoundary M.bandColor j e) ∧
      HEq (L.couponColor q) (M.couponColor j) := by
    obtain ⟨(q|q), rfl⟩ := P.coupons.surjective q <;> dsimp only <;> rw [Equiv.symm_apply_apply]
    · exact transport_coupon P.left Q.left P.placement.left_smooth Q.placement.left_smooth I hl q
    · exact transport_coupon P.right Q.right P.placement.right_smooth Q.placement.right_smooth I hr q
  exact ⟨I, ⟨{
    bands := P.bands.symm.trans Q.bands
    annuli := P.annuli.symm.trans Q.annuli
    coupons := P.coupons.symm.trans Q.coupons
    band_surface := fun i ↦ (band i).1
    band_bases := fun i ↦ (band i).2.1
    band_color := fun i ↦ (band i).2.2
    annulus_surface := fun i ↦ (annulus i).1
    annulus_direction := fun i ↦ (annulus i).2.1
    annulus_color := fun i ↦ (annulus i).2.2
    coupon_surface := fun q ↦ (coupon q).1
    coupon_bases := fun q ↦ (coupon q).2.1
    coupon_attachments := fun q ↦ (coupon q).2.2.1
    coupon_boundary := fun q ↦ (coupon q).2.2.2.1
    coupon_color := fun q ↦ (coupon q).2.2.2.2 }⟩⟩

theorem IsJuxtaposition.isotopyClass_eq (P : IsJuxtaposition G H L) (Q : IsJuxtaposition G H M) :
    L.isotopyClass = M.isotopyClass := by
  obtain ⟨P⟩ := P
  obtain ⟨Q⟩ := Q
  exact (P.ambientIsotopic Q).isotopyClass_eq

end Turaev94.RibbonGraphs
