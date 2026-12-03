/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.ThroughIsotopy
public import Turaev94.RibbonGraphs.RealizationProofs.DrawnSurface

/-!
# Constructing a decorated stack from its two through-band charts

A collared ambient motion which draws both halves of every band supplies the stacked
representative itself. Components meeting the interface are indexed by their initial
boundary slots. The orientation, side followed by the core, and colors are preserved.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

noncomputable section

private theorem image_Icc_halves {α : Type*} {f l h : ℝ → α}
    (lo : ∀ z ∈ Icc 0 1, f (z/2) = l z) (hi : ∀ z ∈ Icc 0 1, f (1/2+z/2) = h z) :
    f '' Icc 0 1 = l '' Icc 0 1 ∪ h '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases he : z ≤ 1/2
    · left
      have ht : 2*z ∈ Icc 0 1 := ⟨by linarith [hz.1],by linarith⟩
      exact ⟨_,ht,by simpa using (lo _ ht).symm⟩
    · right
      have ht : 2*z-1 ∈ Icc 0 1 := ⟨by linarith,by linarith [hz.2]⟩
      exact ⟨_,ht,by rw [← hi _ ht]; congr 1; ring⟩
  · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨_,⟨by linarith [hz.1],by linarith [hz.2]⟩,lo z hz⟩
    · exact ⟨_,⟨by linarith [hz.1],by linarith [hz.2]⟩,hi z hz⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C t s}
  (T : ThroughBands (Fin s.length) G.surface H.surface) (I : AmbientIsotopy) (collar : I.Collared)
  (ga : G.surface.annuli = 0) (ha : H.surface.annuli = 0)
  (gc : G.surface.coupons = 0) (hc : H.surface.coupons = 0)
  (starts : ∀ i, (G.surface.band (T.lower i)).start = strandStart (s.get i) ∧
    (H.surface.band (T.upper i)).start = strandStart (s.get i))
  (colors : ∀ i, G.bandColor (T.lower i) = strandColor (s.get i) ∧ H.bandColor (T.upper i) = strandColor (s.get i))
  (lo : ∀ i p, p ∈ unitSquare → I.endpoint (rectangleParam i (p.1,p.2/2)) =
    compressHeight 0 ((G.surface.band (T.lower i)).param p))
  (hi : ∀ i p, p ∈ unitSquare → I.endpoint (rectangleParam i (p.1,1/2+p.2/2)) =
    compressHeight (1/2) ((H.surface.band (T.upper i)).param p))

include starts lo hi in
theorem ThroughBands.drawnBand_directedSide (i : Fin s.length) :
    (I.drawnBand i (strandStart (s.get i))).directedSide =
      compressHeight 0 '' (G.surface.band (T.lower i)).directedSide ∪
      compressHeight (1/2) '' (H.surface.band (T.upper i)).directedSide := by
  let x : ℝ := if strandStart (s.get i) = .bottom then 1 else 0
  have hx : x ∈ Icc 0 1 := by dsimp [x]; split <;> norm_num
  simp only [Band.directedSide,(starts i).1,(starts i).2,image_image]
  exact image_Icc_halves (fun z hz ↦ lo i (x,z) ⟨hx,hz⟩) (fun z hz ↦ hi i (x,z) ⟨hx,hz⟩)

theorem RibbonSurface.fst_image_compressTangent_band (a : ℝ) (S : RibbonSurface k l) (i : Fin S.bands) :
    Prod.fst '' (compressTangent a '' (S.band i).orientedSupport) = compressHeight a '' (S.band i).support := by
  rw [S.band_support_eq_image i,image_image,image_image]
  rfl

include colors in
theorem ThroughBands.openComponent_carriesColor (A : {A : JoinedBand G.surface H.surface // ¬A.IsClosed G.surface H.surface}) :
    carriesColor G H A.val (strandColor (s.get (T.openComponentEquiv.symm A))) := by
  let b := T.openComponentEquiv
  obtain ⟨i,rfl⟩ := b.surjective A
  change carriesColor G H _ (strandColor (s.get (b.symm (b i))))
  have hci := congrArg (fun j : Fin s.length ↦ strandColor (s.get j)) (b.symm_apply_apply i)
  intro j hj
  apply Eq.trans _ hci.symm
  have he : T.componentEquiv (joinedComponent G.surface H.surface j) = i :=
    (congrArg T.componentEquiv hj).trans (T.componentEquiv.apply_symm_apply i)
  rcases j with j|j
  · change T.lower.symm j = i at he
    subst i
    simpa only [stackBandData,Equiv.apply_symm_apply] using (colors (T.lower.symm j)).1
  · change T.upper.symm j = i at he
    subst i
    simpa only [stackBandData,Equiv.apply_symm_apply] using (colors (T.upper.symm j)).2

include ga ha gc hc starts colors lo hi in
/-- Construct all component identifications and decorated support equalities of the stack. -/
def ThroughBands.stackedDrawn : StackedRepresentative G H (I.drawnTangle collar s).val := by
  let K := (I.drawnTangle collar s).val
  let b := T.openComponentEquiv
  have ori (i : Fin s.length) :
      (K.surface.band i).orientedSupport = compressTangent 0 '' (G.surface.band (T.lower i)).orientedSupport ∪
        compressTangent (1/2) '' (H.surface.band (T.upper i)).orientedSupport :=
    (I.drawnBand_orientedSupport i (strandStart (s.get i))).trans (I.image_verticalBand_of_halves i
      (strandStart (s.get i)) _ _ (lo i) (hi i))
  have sup (i : Fin s.length) :
      (K.surface.band i).support = compressHeight 0 '' (G.surface.band (T.lower i)).support ∪
        compressHeight (1/2) '' (H.surface.band (T.upper i)).support := by
    rw [K.surface.band_support_eq_image i,ori i,image_union,RibbonSurface.fst_image_compressTangent_band,RibbonSurface.fst_image_compressTangent_band]
  let : IsEmpty (Fin K.surface.annuli) := (inferInstance : IsEmpty (Fin 0))
  let : IsEmpty (Fin K.surface.coupons) := (inferInstance : IsEmpty (Fin 0))
  let : IsEmpty (Fin G.surface.annuli) := ⟨fun i ↦ (Fin.cast ga i).elim0⟩
  let : IsEmpty (Fin H.surface.annuli) := ⟨fun i ↦ (Fin.cast ha i).elim0⟩
  let : IsEmpty (Fin G.surface.coupons) := ⟨fun i ↦ (Fin.cast gc i).elim0⟩
  let : IsEmpty (Fin H.surface.coupons) := ⟨fun i ↦ (Fin.cast hc i).elim0⟩
  let : IsEmpty {A : JoinedBand G.surface H.surface // A.IsClosed G.surface H.surface} :=
    ⟨fun A ↦ T.not_isClosed A.val A.property⟩
  refine {
    bands := b.symm
    annuli := Equiv.equivOfIsEmpty _ (Fin 0)
    coupons := Equiv.equivOfIsEmpty _ (Fin 0)
    support := ?_
    band_orientation := ?_
    band_direction := ?_
    band_color := ?_
    joined_annulus_orientation := isEmptyElim
    joined_annulus_direction := isEmptyElim
    joined_annulus_color := isEmptyElim
    lower_annulus := fun i ↦ isEmptyElim i
    upper_annulus := fun i ↦ isEmptyElim i
    lower_coupon := fun i ↦ isEmptyElim i
    upper_coupon := fun i ↦ isEmptyElim i }
  · change K.surface.support = _
    rw [stackedSupport]
    simp only [RibbonPieces.support,iUnion_of_empty,union_empty,image_iUnion]
    change (⋃ i : Fin s.length, (K.surface.band i).support) = _
    simp only [sup,iUnion_union_distrib]
    exact congrArg₂ (fun U V : Set Space ↦ U ∪ V)
      (T.lower.surjective.iUnion_comp (fun j ↦ compressHeight 0 '' (G.surface.band j).support))
      (T.upper.surjective.iUnion_comp (fun j ↦ compressHeight (1/2) '' (H.surface.band j).support))
  · intro A
    obtain ⟨i,rfl⟩ := b.surjective A
    apply Eq.trans (congrArg (fun j : Fin s.length ↦ (K.surface.band j).orientedSupport) (b.symm_apply_apply i))
    exact (ori i).trans (T.iUnion_component i (fun k ↦ compressTangent (stackBandData G H k).1 '' (stackBandData G H k).2.1.orientedSupport)).symm
  · intro A
    obtain ⟨i,rfl⟩ := b.surjective A
    apply Eq.trans (congrArg (fun j : Fin s.length ↦ (K.surface.band j).directedSide) (b.symm_apply_apply i))
    exact (T.drawnBand_directedSide I starts lo hi i).trans (T.iUnion_component i (fun k ↦ compressHeight (stackBandData G H k).1 '' (stackBandData G H k).2.1.directedSide)).symm
  · exact T.openComponent_carriesColor colors

end

end Turaev94.RibbonGraphs
