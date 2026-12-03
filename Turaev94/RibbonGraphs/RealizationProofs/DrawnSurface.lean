/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.DrawnBand

/-!
# A colored image of the vertical diagram

An ambient isotopy stationary near both boundary planes sends a straight diagram to a
collared ribbon surface. Its band colors and starting ends are inherited from the vertical
diagram, and the two surfaces admit a colored matching for the given ambient isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter CategoryTheory
open scoped Topology

noncomputable section

variable (I : AmbientIsotopy) {n : ℕ}

/-- The terminal map is stationary in open horizontal neighborhoods of the boundary planes. -/
def Collared : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p : Space, p.2.2 < δ ∨ 1-δ < p.2.2 → I.endpoint p = p

theorem drawnNormal_boundary (h : I.Collared) {p : Space} (hp : p.2.2 = 0 ∨ p.2.2 = 1) :
    I.drawnNormal p = (0,-1,0) := by
  obtain ⟨δ,hδ,hh⟩ := h
  have hcont : Continuous fun p : Space ↦ p.2.2 := continuous_snd.comp continuous_snd
  have he : I.endpoint =ᶠ[𝓝 p] id := by
    rcases hp with hz|hz
    · exact (hcont.continuousAt.eventually_lt continuousAt_const (hz ▸ hδ)).mono fun x hx ↦ hh x (.inl hx)
    · have htop : 1-δ < p.2.2 := by rw [hz]; linarith
      exact (continuousAt_const.eventually_lt hcont.continuousAt htop).mono fun x hx ↦ hh x (.inr hx)
  have hinv := I.symm.fixed 1 ⟨zero_le_one,le_rfl⟩ p hp
  change I.symm.endpoint p = p at hinv
  rw [drawnNormal,hinv,he.fderiv_eq,fderiv_id]
  rfl

theorem drawnPieces_in_slab (dir : Fin n → Base) {p : Space} (hp : p ∈ (I.drawnPieces dir).support) : p ∈ slab := by
  rw [drawnPieces_support] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  exact I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ ((verticalSurface dir).in_slab _ hq)

theorem drawnPieces_collar (h : I.Collared) (dir : Fin n → Base) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (∀ p : Space, p.2.2 ∈ Icc 0 δ →
        (p ∈ (I.drawnPieces dir).support ↔ ∃ i : Fin n, p ∈ standardInterval i p.2.2)) ∧
      ∀ p : Space, p.2.2 ∈ Icc (1-δ) 1 →
        (p ∈ (I.drawnPieces dir).support ↔ ∃ i : Fin n, p ∈ standardInterval i p.2.2) := by
  obtain ⟨d,hd,hf⟩ := h
  let δ := min (d/2) (1/4)
  have hδ : 0 < δ := lt_min (half_pos hd) (by norm_num)
  have hdδ : δ < d := (min_le_left ..).trans_lt (half_lt_self hd)
  have hsmall : δ < 1/2 := (min_le_right ..).trans_lt (by norm_num)
  have hmem (p : Space) (hs : p ∈ slab) (he : I.endpoint p = p) :
      p ∈ (I.drawnPieces dir).support ↔ ∃ i : Fin n, p ∈ standardInterval i p.2.2 := by
    rw [I.drawnPieces_support]
    have eq : p ∈ I.endpoint '' (verticalPieces dir).support ↔ p ∈ (verticalPieces dir).support := by
      constructor
      · rintro ⟨q,hq,hqp⟩
        exact I.leftInvOn_endpoint.injOn ((verticalSurface dir).in_slab q hq) hs (hqp.trans he.symm) ▸ hq
      · intro hp
        exact ⟨p,hp,he⟩
    rw [eq,mem_verticalPieces]
    exact and_iff_left hs
  refine ⟨δ,hδ,hsmall,fun p hp ↦ hmem p ⟨hp.1,by linarith [hp.2]⟩
    (hf p (.inl (hp.2.trans_lt hdδ))), fun p hp ↦ hmem p ⟨by linarith [hp.1],hp.2⟩
    (hf p (.inr (by linarith [hp.1])))⟩

def drawnSurface (h : I.Collared) (dir : Fin n → Base) : RibbonSurface n n where
  toRibbonPieces := I.drawnPieces dir
  arity q := q.elim0
  ends := verticalEnds n
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by cases e <;> exact I.drawnBand_base ..
  disjoint_bands := I.drawnBand_disjoint dir
  disjoint_annuli i := i.elim0
  disjoint_coupons q := q.elim0
  band_annulus _ a := a.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab _ hp := I.drawnPieces_in_slab dir hp
  smooth_seams p hp := by
    refine ⟨univ,fun q ↦ (I.symm.endpoint q).2.1,isOpen_univ,trivial,I.endpoint_depth_function,
      I.endpoint_depth_regular (I.drawnPieces_in_slab dir hp),?_⟩
    rintro q ⟨_,hq⟩
    rw [drawnPieces_support] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    change (I.symm.endpoint (I.endpoint x)).2.1 = 0
    rw [I.leftInvOn_endpoint ((verticalSurface dir).in_slab _ hx)]
    obtain ⟨⟨i,hi⟩,_⟩ := (mem_verticalPieces dir _).mp hx
    exact hi.2.1
  orientation := ⟨I.drawnNormal,I.continuous_drawnNormal.continuousOn,fun i ↦ I.drawnBand_positive i (dir i),
    fun a ↦ a.elim0,fun q ↦ q.elim0,by
      intro p _ hp
      rw [I.drawnNormal_boundary h hp]
      norm_num [orientedVolume]⟩
  collars := I.drawnPieces_collar h dir

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

def drawnTangle (h : I.Collared) (s : List (SignedColor C)) : ColoredRibbonTangle C s s :=
  ⟨{ (verticalTangle s).val with surface := I.drawnSurface h (fun i ↦ strandStart s[i]) },rfl⟩

theorem ambientIsotopic_drawnTangle (h : I.Collared) (s : List (SignedColor C)) :
    AmbientIsotopic (verticalTangle s).val (I.drawnTangle h s).val := by
  refine ⟨I,⟨{
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_surface i := (I.drawnBand_orientedSupport i (strandStart s[i])).symm
    band_bases i := ⟨Equiv.refl _,rfl,fun e ↦ ?_⟩
    band_color _ := rfl
    annulus_surface a := a.elim0
    annulus_direction a := a.elim0
    annulus_color a := a.elim0
    coupon_surface q := q.elim0
    coupon_bases q := q.elim0
    coupon_attachments q := q.elim0
    coupon_boundary q := q.elim0
    coupon_color q := q.elim0 }⟩⟩
  exact SmoothPatch.image_base_of_endpoint (P := (verticalBand i (strandStart s[i])).toSmoothPatch)
    (Q := (I.drawnBand i (strandStart s[i])).toSmoothPatch) (fun _ _ ↦ rfl) e

end

end Turaev94.RibbonGraphs.AmbientIsotopy
