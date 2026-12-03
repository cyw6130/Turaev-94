/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainPieces
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Exact identifications between directed strip charts

Intersecting strips in opposite half-slabs meet over one actual boundary
slot. Injectivity in each closed square fixes the longitudinal endpoints,
and agreement of the chart germs fixes the transverse coordinate as well.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

private theorem slot_of_compressed_contact (G : RibbonSurface k l) (H : RibbonSurface l m)
    {b : Fin G.bands} {c : Fin H.bands} {p : Space}
    (hb : p ∈ compressedBand G H (.inl b)) (hc : p ∈ compressedBand G H (.inr c)) :
    ∃ i : Fin l, let g := G.freeEnd .top i; let h := H.freeEnd .bottom i
      g.1 = b ∧ h.1 = c ∧ p ∈ compressHeight 0 '' (G.band g.1).base g.2 ∧
        p ∈ compressHeight (1/2) '' (H.band h.1).base h.2 := by
  obtain ⟨x,y,z⟩ := p
  have hlo := (mem_compressHeight_image 0 _ x y z).mp hb
  have hhi := (mem_compressHeight_image (1/2) _ x y z).mp hc
  have hs := G.band_subset b hlo
  have ht := H.band_subset c hhi
  have low : 2*(z-0) = 1 := by linarith [(G.in_slab _ hs).2,(H.in_slab _ ht).1]
  have high : 2*(z-1/2) = 0 := by linarith
  rw [low] at hs hlo
  rw [high] at hhi
  obtain ⟨i,hi⟩ := (G.mem_top_iff x y).mp hs
  have ga : (x,y,1) ∈ (G.band (G.freeEnd .top i).1).base (G.freeEnd .top i).2 :=
    (G.base_freeEnd .top i).symm ▸ hi
  have ha : (x,y,0) ∈ (H.band (H.freeEnd .bottom i).1).base (H.freeEnd .bottom i).2 :=
    (H.base_freeEnd .bottom i).symm ▸ (mem_standardInterval_change_height i x y 1 0).mp hi
  exact ⟨i,(boundary_band_eq G _ hlo _ _ ga).symm,(boundary_band_eq H _ hhi _ _ ha).symm,
    (mem_compressHeight_image 0 _ _ _ _).mpr (low ▸ ga),
    (mem_compressHeight_image (1/2) _ _ _ _).mpr (high ▸ ha)⟩

private theorem eq_base_coordinate (B : Band) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (a : Base)
    (h : B.param q ∈ B.base a) : q.2 = a.coordinate := by
  obtain ⟨x,hx,he⟩ := h
  have mem : (x,a.coordinate) ∈ unitSquare := ⟨hx,by cases a <;> norm_num [Base.coordinate]⟩
  exact congrArg Prod.snd (B.embedding hq mem he.symm)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {r s t : List (SignedColor C)}
variable {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}

namespace ChainPieces

variable (P : ChainPieces G H)

private theorem width_eq {b c : StackBand G.surface H.surface} (h : StackBand.Step G H b c)
    {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (he : (P.band b).param p = (P.band c).param q) (hb : p.2 = 1) (_hc : q.2 = 0) : p.1 = q.1 := by
  have eq := (P.matched b c h p.1).eq_of_nhds
  change (P.band b).param (p.1,0+1) = (P.band c).param (p.1,0) at eq
  rw [zero_add,← hb,Prod.mk.eta] at eq
  have hm : (p.1,0) ∈ unitSquare := ⟨hp.1,le_rfl,zero_le_one⟩
  exact (Prod.mk.inj (show (p.1,0) = (q.1,q.2) from (P.band c).embedding hm hq (eq.symm.trans he))).1

/-- A contact in the forward direction, with identical transverse parameter. -/
def ForwardContact (b c : StackBand G.surface H.surface) (p q : ℝ × ℝ) : Prop :=
  StackBand.Step G H b c ∧ p.2 = 1 ∧ q.2 = 0 ∧ p.1 = q.1

private theorem opposite_halves {b : Fin G.surface.bands} {c : Fin H.surface.bands}
    {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (he : (P.band (.inl b)).param p = (P.band (.inr c)).param q) :
    ForwardContact (G := G) (H := H) (.inl b) (.inr c) p q ∨
      ForwardContact (G := G) (H := H) (.inr c) (.inl b) q p := by
  have lhs : (P.band (.inl b)).param p ∈ compressedBand G.surface H.surface (.inl b) := (P.support (.inl b)) ▸ mem_image_of_mem (P.band (.inl b)).param hp
  have rhs : (P.band (.inr c)).param q ∈ compressedBand G.surface H.surface (.inr c) := (P.support (.inr c)) ▸ mem_image_of_mem (P.band (.inr c)).param hq
  obtain ⟨i,hb,hc,memL,memH⟩ := slot_of_compressed_contact G.surface H.surface lhs (he.symm ▸ rhs)
  subst b c
  let l := G.surface.freeEnd .top i
  let u := H.surface.freeEnd .bottom i
  let B := G.surface.band l.1
  let D := H.surface.band u.1
  have sign : B.start = l.2 ↔ D.start ≠ u.2 := by
    have signed := (G.output_colors i).trans (H.input_colors i).symm
    simp only [RibbonSurface.signedColor] at signed
    change (G.surface.band _).start = _ ↔ (H.surface.band _).start ≠ _
    split at signed <;> split at signed <;> simp_all [l,u,RibbonSurface.freeEnd,Base.freePort]
  have lo (a : Base) (ha : (if a = .bottom then B.start else B.start.opposite) = l.2) :
      p.2 = a.coordinate := by
    apply eq_base_coordinate (P.band (.inl l.1)) hp
    rw [P.bases]
    change _ ∈ compressHeight 0 '' B.base (if a = .bottom then B.start else B.start.opposite)
    rw [ha]; exact memL
  have hi (a : Base) (ha : (if a = .bottom then D.start else D.start.opposite) = u.2) :
      q.2 = a.coordinate := by
    apply eq_base_coordinate (P.band (.inr u.1)) hq
    rw [P.bases]
    change _ ∈ compressHeight (1/2) '' D.base (if a = .bottom then D.start else D.start.opposite)
    rw [ha]; exact he ▸ memH
  by_cases h : B.start = l.2
  · have d : D.start.opposite = u.2 := ((Base.eq_opposite_iff_ne ..).mpr (Ne.symm (sign.mp h))).symm
    have step : StackBand.Step G H (.inr u.1) (.inl l.1) := ⟨i,Or.inr ⟨Prod.ext rfl d,Prod.ext rfl h⟩⟩
    exact Or.inr ⟨step,hi .top d,lo .bottom h,P.width_eq step hq hp he.symm (hi .top d) (lo .bottom h)⟩
  · have d : D.start = u.2 := Classical.not_not.mp (h ∘ sign.mpr)
    have b : B.start.opposite = l.2 := ((Base.eq_opposite_iff_ne ..).mpr (Ne.symm h)).symm
    have step : StackBand.Step G H (.inl l.1) (.inr u.1) := ⟨i,Or.inl ⟨Prod.ext rfl b,Prod.ext rfl d⟩⟩
    exact Or.inl ⟨step,lo .top b,hi .bottom d,P.width_eq step hp hq he (lo .top b) (hi .bottom d)⟩

/-- Different pieces have exactly the permitted endpoint identifications. -/
theorem contact {b c : StackBand G.surface H.surface} (hne : b ≠ c)
    {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (he : (P.band b).param p = (P.band c).param q) :
    ForwardContact (G := G) (H := H) b c p q ∨ ForwardContact (G := G) (H := H) c b q p := by
  have hb : (P.band b).param p ∈ compressedBand G.surface H.surface b :=
    P.support b ▸ mem_image_of_mem _ hp
  have hc : (P.band b).param p ∈ compressedBand G.surface H.surface c :=
    he.symm ▸ P.support c ▸ mem_image_of_mem _ hq
  cases b <;> cases c
  case inl.inr => exact P.opposite_halves hp hq he
  case inr.inl => exact (P.opposite_halves hq hp he.symm).symm
  case inl.inl b c =>
    have d := disjoint_image_of_injective (compressHeight_injective 0)
      (G.surface.disjoint_bands (show b ≠ c from fun h ↦ hne (congrArg Sum.inl h)))
    exact (disjoint_left.mp d hb hc).elim
  case inr.inr b c =>
    have d := disjoint_image_of_injective (compressHeight_injective (1/2))
      (H.surface.disjoint_bands (show b ≠ c from fun h ↦ hne (congrArg Sum.inr h)))
    exact (disjoint_left.mp d hb hc).elim

end ChainPieces

end Turaev94.RibbonGraphs
