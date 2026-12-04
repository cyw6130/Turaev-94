/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelPieces

/-!
# The embedded surfaces on the two sides of a coupon slide

The extra through band and the flat coupon packet are disjoint compact sets.
On the packet the depth coordinate cuts out the planar sheet. On the passing
band the defining equation subtracts its height-dependent depth.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.CouponSlide

open Set ElementaryCoupon

variable {k l : ℕ} (early : Bool) (sign : CrossingSign) (dirs : BandIndex k l → Base)

private theorem pass_base (k l : ℕ) (dir : Base) (e : Base) :
    (passBand k l early sign dir).base e =
      match e with
      | .bottom => standardInterval (0 : Fin (k+1)) 0
      | .top => standardInterval (Fin.last l) 1 := by
  rw [passBand, shiftedBand_base]
  ext p
  cases e with
  | bottom =>
    constructor
    · rintro ⟨h, he⟩
      change p.2.2 = 0 at he
      have b := (passBand_collar k l early sign dir .bottom (p := p) (by rw [he]; norm_num)).mp h
      exact he ▸ b
    · intro h
      have he : p.2.2 = 0 := h.2.2
      exact ⟨(passBand_collar k l early sign dir .bottom (p := p) (by rw [he]; norm_num)).mpr (he.symm ▸ h), he⟩
  | top =>
    constructor
    · rintro ⟨h,he⟩
      change p.2.2 = 1 at he
      have b := (passBand_collar k l early sign dir .top (p := p) (by rw [he]; norm_num)).mp h
      exact he ▸ b
    · intro h
      have he : p.2.2 = 1 := h.2.2
      exact ⟨(passBand_collar k l early sign dir .top (p := p) (by rw [he]; norm_num)).mpr (he.symm ▸ h), he⟩

private theorem pairwise_bands :
    Pairwise fun i j ↦ Disjoint (chart early sign dirs i).support (chart early sign dirs j).support := by
  have sub (j : Fin k ⊕ Fin l) : (chart early sign dirs (some j)).support ⊆ flatSupport k l :=
    fun _ h ↦ .inl (mem_iUnion.mpr ⟨j,h⟩)
  have sep := passBand_disjoint_flatSupport k l early sign (dirs none)
  rintro (_|i) (_|j) ne
  · exact (ne rfl).elim
  · exact sep.mono_right (sub j)
  · exact (sep.mono_right (sub i)).symm
  · exact box_support_disjoint (fun h ↦ ne (congrArg some (combIndex_injective k l h)))

private theorem smooth_seams {p : Space} (hp : p ∈ (pieces k l early sign dirs).support) :
    ∃ (U : Set Space) (g : Space → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
      fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ (pieces k l early sign dirs).support, g x = 0 := by
  rw [support_pieces] at hp ⊢
  have disj := disjoint_left.mp (passBand_disjoint_flatSupport k l early sign (dirs none))
  rcases hp with h|h
  · refine ⟨(flatSupport k l)ᶜ, heightSheet (depth sign), (isCompact_flatSupport k l).isClosed.isOpen_compl,
      disj h, transverseCoord.contDiff.sub ((contDiff_depth sign).comp contDiff_snd.snd),
      heightSheet_regular _ (contDiff_depth sign) _, ?_⟩
    rintro x ⟨hx,holding⟩
    exact ((mem_shiftedBand_iff ..).mp (holding.resolve_right hx)).1.2.1
  · refine ⟨(passBand k l early sign (dirs none)).supportᶜ, transverseCoord,
      (SmoothPatch.isCompact_support _).isClosed.isOpen_compl, (fun hp ↦ disj hp h),
      transverseCoord.contDiff, ?_, fun x hx ↦ flatSupport_planar _ _ (hx.2.resolve_left hx.1)⟩
    rw [transverseCoord.hasFDerivAt.fderiv]
    intro e
    have := DFunLike.congr_fun e (0,1,0)
    norm_num [transverseCoord] at this

/-- The collared ribbon surface with the crossing block below or above the coupon. -/
def surface (k l : ℕ) (early : Bool) (sign : CrossingSign) (dirs : BandIndex k l → Base) :
    RibbonSurface (k+1) (l+1) where
  toRibbonPieces := pieces k l early sign dirs
  arity _ := slotCount k l
  ends := ((bandIndex k l).prodCongr (Equiv.refl Base)).trans (ports k l)
  interval _ := combSlot k l
  ordered _ e i j h := by
    cases e with
    | bottom => exact slot_ordered (k+1) l .bottom (Fin.succ_lt_succ_iff.mpr h)
    | top => exact slot_ordered (k+1) l .top h
  base_eq b e := by
    change Fin (k+l+1) at b
    have ends_eq : (((bandIndex k l).prodCongr (Equiv.refl Base)).trans (ports k l)) (b,e) =
        ports k l (bandIndex k l b,e) := rfl
    dsimp only [pieces]
    erw [ends_eq]
    change (chart early sign dirs (bandIndex k l b)).base e = _
    generalize bandIndex k l b = i
    rcases i with _ | (i|j) <;> cases e
    · exact pass_base early sign k l _ .bottom
    · exact pass_base early sign k l _ .top
    · exact box_base i.succ .bottom .bottom
    · exact (box_base i.succ .bottom .top).trans (slot_image (k+1) l .bottom i.succ).symm
    · exact (box_base j .top .bottom).trans (slot_image (k+1) l .top j).symm
    · exact box_base j .top .top
  disjoint_bands i j ne := by exact pairwise_bands early sign dirs (fun h ↦ ne ((bandIndex k l).injective h))
  disjoint_annuli i := i.elim0
  disjoint_coupons _ _ h := (h (Subsingleton.elim (α := Fin 1) _ _)).elim
  band_annulus _ a := a.elim0
  coupon_annulus _ a := a.elim0
  band_coupon b q p := by
    change Fin (k+l+1) at b
    change Fin 1 at q
    obtain rfl : q = (0 : Fin 1) := Subsingleton.elim _ _
    change p ∈ (chart early sign dirs (bandIndex k l b)).support ∩ (couponBox (k+1) l).rectangle.support ↔
      ∃ e side i, ports k l (bandIndex k l b,e) = .coupon 0 side i ∧
        p ∈ (chart early sign dirs (bandIndex k l b)).base e
    generalize bandIndex k l b = i
    rcases i with _ | (i|j)
    · constructor
      · rintro ⟨x,y⟩
        exact (disjoint_left.mp (passBand_disjoint_flatSupport k l early sign _) x (.inr y)).elim
      · rintro ⟨e,side,i,h,_⟩
        cases e <;> cases h
    · apply (band_contact (k := k+1) (l := l) .bottom i.succ p).trans
      constructor
      · intro h
        exact ⟨.top,.bottom,i,rfl,(box_base i.succ .bottom .top).symm ▸ h⟩
      · rintro ⟨e,side,j,h,mem⟩
        cases e with
        | bottom => cases h
        | top => exact (box_base i.succ .bottom .top) ▸ mem
    · apply (band_contact (k := k+1) (l := l) .top j p).trans
      constructor
      · intro h
        exact ⟨.bottom,.top,j,rfl,(box_base j .top .bottom).symm ▸ h⟩
      · rintro ⟨e,side,i,h,mem⟩
        cases e with
        | top => cases h
        | bottom => exact (box_base j .top .bottom) ▸ mem
  in_slab p hp := by
    rw [support_pieces] at hp
    rcases hp with h|(h|h)
    · exact ((mem_shiftedBand_iff ..).mp h).2
    · obtain ⟨i|j,hi⟩ := mem_iUnion.mp h
      · have b := ((box_support i.succ .bottom p).mp hi).2
        exact ⟨b.1,b.2.trans (by norm_num [bandBox])⟩
      · have b := ((box_support j .top p).mp hi).2
        exact ⟨(by norm_num [bandBox] : 0 ≤ (bandBox j .top).bottom).trans b.1,b.2⟩
    · have b := ((mem_couponBox _ _ p).mp h).2.2
      exact ⟨by linarith [b.1], by linarith [b.2]⟩
  smooth_seams _ := by exact smooth_seams early sign dirs
  orientation := by
    refine ⟨fun _ ↦ (0,-1,0),continuousOn_const,?_,fun i ↦ i.elim0, fun _ ↦ FlatBox.positivelyOriented _,
      fun _ _ _ ↦ by norm_num [orientedVolume]⟩
    intro b
    change (chart early sign dirs (bandIndex k l b)).positivelyOriented _
    cases bandIndex k l b with
    | some j => exact FlatBox.positivelyOriented _
    | none =>
      intro p _
      change 0 < orientedVolume (fderiv ℝ (shiftedParam _ _ _) p (1,0)) (fderiv ℝ (shiftedParam _ _ _) p (0,1)) (0,-1,0)
      rw [shiftedParam_fderiv _ (contDiff_passOffset ..) (contDiff_depth sign)]
      norm_num [orientedVolume, verticalLinear, shiftLinear]
  collars := ⟨1/48, by norm_num, by norm_num, fun _ ↦ (pieces_collar k l early sign dirs).1,
    fun _ ↦ (pieces_collar k l early sign dirs).2⟩

end Turaev94.RibbonGraphs.CouponSlide
