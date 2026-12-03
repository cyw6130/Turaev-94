/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Elementary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Elementary coupons in standard position

The coupon in I.2.2, Figure 2.4, is a plane rectangle with a band from each lower boundary
interval to its bottom base and from its top base to each upper boundary interval. The slots
on both bases increase in the positive first coordinate.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set

noncomputable section

/-- The horizontal and vertical coordinate intervals of an oriented rectangle in the picture
plane. -/
structure FlatBox where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  width_pos : left < right
  height_pos : bottom < top

namespace FlatBox

/-- Linear part of the oriented affine rectangle chart. -/
def linear (B : FlatBox) : (ℝ × ℝ) →L[ℝ] Space :=
  ((B.right-B.left) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((B.top-B.bottom) • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The rectangle coordinates. -/
def point (B : FlatBox) (p : ℝ × ℝ) : Space := (B.left,0,B.bottom) + B.linear p

theorem point_apply (B : FlatBox) (u v : ℝ) :
    B.point (u,v) = (B.left+(B.right-B.left)*u,0,B.bottom+(B.top-B.bottom)*v) := by
  change (B.left+(B.right-B.left)*u,0+0,B.bottom+(B.top-B.bottom)*v) = _
  rw [zero_add]

theorem point_fderiv (B : FlatBox) (p : ℝ × ℝ) : fderiv ℝ B.point p = B.linear :=
  (B.linear.hasFDerivAt.const_add (B.left,0,B.bottom)).fderiv

theorem linear_injective (B : FlatBox) : Function.Injective B.linear := by
  intro a b h
  have hx := congrArg Prod.fst h
  have hz := congrArg (fun p : Space ↦ p.2.2) h
  exact Prod.ext (mul_left_cancel₀ (sub_pos.mpr B.width_pos).ne' hx)
    (mul_left_cancel₀ (sub_pos.mpr B.height_pos).ne' hz)

/-- The embedded rectangle with this coordinate box. -/
def rectangle (B : FlatBox) : Rectangle where
  param := B.point
  smooth := contDiff_const.add B.linear.contDiff
  immersion p _ := by
    rw [B.point_fderiv]
    exact B.linear_injective
  embedding := fun _ _ _ _ h ↦ B.linear_injective (add_left_cancel h)

theorem mem_support_iff (B : FlatBox) (p : Space) :
    p ∈ B.rectangle.support ↔ p.1 ∈ Icc B.left B.right ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc B.bottom B.top := by
  rcases p with ⟨x,y,z⟩
  constructor
  · rintro ⟨⟨s,t⟩,⟨hs,ht⟩,h⟩
    change B.point (s,t) = (x,y,z) at h
    rw [point_apply] at h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    refine ⟨⟨?_,?_⟩,rfl,⟨?_,?_⟩⟩
    · nlinarith [mul_nonneg (sub_pos.mpr B.width_pos).le hs.1]
    · nlinarith [mul_nonneg (sub_pos.mpr B.width_pos).le (sub_nonneg.mpr hs.2)]
    · nlinarith [mul_nonneg (sub_pos.mpr B.height_pos).le ht.1]
    · nlinarith [mul_nonneg (sub_pos.mpr B.height_pos).le (sub_nonneg.mpr ht.2)]
  · rintro ⟨hx,rfl,hz⟩
    refine ⟨((x-B.left)/(B.right-B.left),(z-B.bottom)/(B.top-B.bottom)), ⟨?_,?_⟩, ?_⟩
    · exact ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr B.width_pos).le,
        (div_le_one (sub_pos.mpr B.width_pos)).2 (sub_le_sub_right hx.2 _)⟩
    · exact ⟨div_nonneg (sub_nonneg.mpr hz.1) (sub_pos.mpr B.height_pos).le,
        (div_le_one (sub_pos.mpr B.height_pos)).2 (sub_le_sub_right hz.2 _)⟩
    · change B.point _ = _
      rw [point_apply, mul_div_cancel₀ _ (sub_pos.mpr B.width_pos).ne',
        mul_div_cancel₀ _ (sub_pos.mpr B.height_pos).ne']
      congr 2 <;> ring

/-- Heights of the two bases of the rectangle. -/
def baseHeight (B : FlatBox) : Base → ℝ
  | .bottom => B.bottom
  | .top => B.top

theorem mem_base_iff (B : FlatBox) (e : Base) (p : Space) :
    p ∈ B.rectangle.base e ↔ p.1 ∈ Icc B.left B.right ∧ p.2.1 = 0 ∧ p.2.2 = B.baseHeight e := by
  rcases p with ⟨x,y,z⟩
  have height : B.bottom+(B.top-B.bottom)*e.coordinate = B.baseHeight e := by
    cases e <;> simp only [Base.coordinate, baseHeight, mul_zero, add_zero, mul_one, add_sub_cancel]
  constructor
  · intro h
    have hs := (B.mem_support_iff _).1 (B.rectangle.base_subset_support e h)
    obtain ⟨s,_,h⟩ := h
    change B.point _ = _ at h
    rw [point_apply, height] at h
    exact ⟨hs.1,hs.2.1,(congrArg (fun p : Space ↦ p.2.2) h).symm⟩
  · rintro ⟨hx,rfl,rfl⟩
    refine ⟨(x-B.left)/(B.right-B.left), ⟨div_nonneg (sub_nonneg.mpr hx.1)
      (sub_pos.mpr B.width_pos).le, (div_le_one (sub_pos.mpr B.width_pos)).2
        (sub_le_sub_right hx.2 _)⟩, ?_⟩
    change B.point _ = _
    rw [point_apply, height, mul_div_cancel₀ _ (sub_pos.mpr B.width_pos).ne']
    congr 2
    ring

theorem positivelyOriented (B : FlatBox) :
    B.rectangle.positivelyOriented fun _ ↦ (0,-1,0) := by
  intro p _
  change 0 < orientedVolume (fderiv ℝ B.point p _) (fderiv ℝ B.point p _) _
  rw [B.point_fderiv]
  simpa [linear, orientedVolume, mul_comm] using mul_pos (sub_pos.mpr B.width_pos)
    (sub_pos.mpr B.height_pos)

end FlatBox

namespace ElementaryCoupon

/-- Width of the coupon, extending past the outermost attachment on either base. -/
def span (k l : ℕ) : ℝ := k + l + 2

theorem span_pos (k l : ℕ) : 0 < span k l := by unfold span; positivity

/-- The central coupon in its standard position. -/
def couponBox (k l : ℕ) : FlatBox := ⟨0,span k l,1/3,2/3,span_pos k l,by norm_num⟩

/-- Height of the contact with the bottom or top of the coupon. -/
def contactHeight : Base → ℝ
  | .bottom => 1/3
  | .top => 2/3

/-- The bands at the lower and upper bases have this rectangular support. -/
def bandBox {n : ℕ} (i : Fin n) : Base → FlatBox
  | .bottom => ⟨i.val+1-1/10,i.val+1+1/10,0,1/3,by linarith,by norm_num⟩
  | .top => ⟨i.val+1-1/10,i.val+1+1/10,2/3,1,by linarith,by norm_num⟩

def slotCount (k l : ℕ) : Base → ℕ
  | .bottom => k
  | .top => l

theorem slot_lt_span (k l : ℕ) (side : Base) (i : Fin (slotCount k l side)) :
    (i.val : ℝ) + 1 + 1/10 < span k l := by
  have h : i.val < k+l := by
    have hi := i.isLt
    cases side <;> simp only [slotCount] at hi <;> omega
  unfold span
  have h' : (i.val : ℝ) < (k:ℝ) + l := by exact_mod_cast h
  linarith

/-- The occupied chart coordinate interval on the coupon. -/
def slot (k l : ℕ) (side : Base) (i : Fin (slotCount k l side)) : AttachmentInterval where
  left := (i.val+1-1/10) / span k l
  right := (i.val+1+1/10) / span k l
  left_pos := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) i.val]) (span_pos _ _)
  lt := (div_lt_div_iff_of_pos_right (span_pos _ _)).2 (by linarith)
  right_lt_one := (div_lt_one (span_pos _ _)).2 (slot_lt_span _ _ _ _)

theorem slot_ordered (k l : ℕ) (side : Base) {i j : Fin (slotCount k l side)} (h : i < j) :
    (slot k l side i).right < (slot k l side j).left := by
  apply (div_lt_div_iff_of_pos_right (span_pos _ _)).2
  have hn : i.val + 1 ≤ j.val := h
  have hr : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hn
  linarith

theorem slot_image (k l : ℕ) (side : Base) (i : Fin (slotCount k l side)) :
    (fun s ↦ (couponBox k l).point (s,side.coordinate)) ''
      Icc (slot k l side i).left (slot k l side i).right = standardInterval i (contactHeight side) := by
  have he : (couponBox k l).bottom + ((couponBox k l).top-(couponBox k l).bottom)*side.coordinate
      = contactHeight side := by cases side <;> norm_num [couponBox, Base.coordinate, contactHeight]
  change 1/3+(2/3-1/3)*side.coordinate = contactHeight side at he
  ext ⟨x,y,z⟩
  simp only [mem_image, FlatBox.point_apply, couponBox, he, sub_zero, zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨s,hs,rfl,rfl,rfl⟩
    have hlo := (div_le_iff₀ (span_pos k l)).1 hs.1
    have hhi := (le_div_iff₀ (span_pos k l)).1 hs.2
    exact ⟨⟨by linarith, by linarith⟩,rfl,rfl⟩
  · rintro ⟨⟨h,h'⟩,rfl,rfl⟩
    exact ⟨x / span k l, ⟨(div_le_div_iff_of_pos_right (span_pos _ _)).2 h,
      (div_le_div_iff_of_pos_right (span_pos _ _)).2 h'⟩,
      mul_div_cancel₀ x (span_pos _ _).ne', rfl,rfl⟩

/-- The two ends of each band, before translating its index to `Fin (k+l)`. -/
def sumEnds (k l : ℕ) :
    (Fin k ⊕ Fin l) × Base ≃ Port k l 1 (fun _ ↦ slotCount k l) where
  toFun
    | (.inl i,.bottom) => .input i
    | (.inl i,.top) => .coupon 0 .bottom i
    | (.inr j,.bottom) => .coupon 0 .top j
    | (.inr j,.top) => .output j
  invFun
    | .input i => (.inl i,.bottom)
    | .output j => (.inr j,.top)
    | .coupon _ .bottom i => (.inl i,.top)
    | .coupon _ .top j => (.inr j,.bottom)
  left_inv := by rintro ⟨(_|_),(_|_)⟩ <;> rfl
  right_inv := by
    intro p
    cases p with
    | input i => rfl
    | output j => rfl
    | coupon q e i =>
      fin_cases q
      cases e <;> rfl

def ends (k l : ℕ) := (finSumFinEquiv.symm.prodCongr (Equiv.refl Base)).trans (sumEnds k l)

/-- Which flat box gives a band at each end of the coupon. -/
def boxes {k l : ℕ} : Fin k ⊕ Fin l → FlatBox
  | .inl i => bandBox i .bottom
  | .inr j => bandBox j .top

abbrev pieces {k l : ℕ} (dir : Fin k ⊕ Fin l → Base) : RibbonPieces where
  bands := k + l
  annuli := 0
  coupons := 1
  band b := ⟨(boxes (finSumFinEquiv.symm b)).rectangle, dir (finSumFinEquiv.symm b)⟩
  annulus := Fin.elim0
  coupon _ := ⟨(couponBox k l).rectangle⟩

theorem mem_pieces_iff {k l : ℕ} (dir : Fin k ⊕ Fin l → Base) (p : Space) :
    p ∈ (pieces dir).support ↔
      (∃ a : Fin k ⊕ Fin l, p ∈ (boxes a).rectangle.support) ∨
      p ∈ (couponBox k l).rectangle.support := by
  simp only [RibbonPieces.support,pieces,mem_union,mem_iUnion,IsEmpty.exists_iff,or_false,
    exists_const]
  rw [finSumFinEquiv.symm.exists_congr_left]
  simp only [Equiv.apply_symm_apply]

theorem box_base {n : ℕ} (i : Fin n) (side e : Base) :
    (bandBox i side).rectangle.base e = standardInterval i ((bandBox i side).baseHeight e) := by
  ext p
  rw [FlatBox.mem_base_iff]
  cases side <;> rfl

theorem box_support {n : ℕ} (i : Fin n) (side : Base) (p : Space) :
    p ∈ (bandBox i side).rectangle.support ↔
      p ∈ standardInterval i p.2.2 ∧ p.2.2 ∈ Icc (bandBox i side).bottom (bandBox i side).top := by
  rw [FlatBox.mem_support_iff]
  cases side <;> simp only [bandBox, standardInterval,mem_ofPred_eq,and_true,and_assoc]

theorem mem_couponBox (k l : ℕ) (p : Space) :
    p ∈ (couponBox k l).rectangle.support ↔ p.1 ∈ Icc 0 (span k l) ∧
      p.2.1 = 0 ∧ p.2.2 ∈ Icc (1/3) (2/3) := (couponBox k l).mem_support_iff _

theorem contact_inside {k l : ℕ} (side : Base) (i : Fin (slotCount k l side)) {p : Space}
    (h : p ∈ standardInterval i (contactHeight side)) : p ∈ (couponBox k l).rectangle.support := by
  rw [mem_couponBox]
  have hr := slot_lt_span k l side i
  have hn : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  refine ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2.1,?_⟩
  rw [h.2.2]
  cases side <;> norm_num [contactHeight]

theorem ends_apply {k l : ℕ} (a : Fin k ⊕ Fin l) (e : Base) :
    ends k l (finSumFinEquiv a,e) = sumEnds k l (a,e) := by
  simp only [ends,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply,Equiv.refl_apply]

theorem band_at {k l : ℕ} (dir : Fin k ⊕ Fin l → Base) (a : Fin k ⊕ Fin l) :
    (pieces dir).band (finSumFinEquiv a) = ⟨(boxes a).rectangle,dir a⟩ := by
  simp only [Equiv.symm_apply_apply]

theorem band_contact {k l : ℕ} (e : Base) (i : Fin (slotCount k l e)) (p : Space) :
    p ∈ (bandBox i e).rectangle.support ∩ (couponBox k l).rectangle.support ↔
      p ∈ standardInterval i (contactHeight e) := by
  rw [mem_inter_iff, box_support, mem_couponBox]
  constructor
  · rintro ⟨⟨hb,hz⟩,hq⟩
    refine ⟨hb.1,hb.2.1,?_⟩
    cases e <;> simp only [bandBox,contactHeight] at hz ⊢ <;> linarith [hz.1,hz.2,hq.2.2.1,hq.2.2.2]
  · intro h
    refine ⟨⟨⟨h.1,h.2.1,rfl⟩,?_⟩,(mem_couponBox k l p).1 (contact_inside e i h)⟩
    rw [h.2.2]
    cases e <;> norm_num [contactHeight,bandBox]

theorem box_support_disjoint {k l : ℕ} {a b : Fin k ⊕ Fin l} (h : a ≠ b) :
    Disjoint (boxes a).rectangle.support (boxes b).rectangle.support := by
  rw [Set.disjoint_left]
  intro p ha hb
  rcases a with i|i <;> rcases b with j|j
  · have hi := (box_support i .bottom p).1 ha
    have hj := (box_support j .bottom p).1 hb
    exact Set.disjoint_left.mp (standardInterval_disjoint (fun e ↦ h (congrArg Sum.inl e)) _) hi.1 hj.1
  · have hi := (box_support i .bottom p).1 ha
    have hj := (box_support j .top p).1 hb
    have hlo : p.2.2 ≤ 1/3 := hi.2.2
    have hhi : 2/3 ≤ p.2.2 := hj.2.1
    linarith
  · have hi := (box_support i .top p).1 ha
    have hj := (box_support j .bottom p).1 hb
    have hlo : p.2.2 ≤ 1/3 := hj.2.2
    have hhi : 2/3 ≤ p.2.2 := hi.2.1
    linarith
  · have hi := (box_support i .top p).1 ha
    have hj := (box_support j .top p).1 hb
    exact Set.disjoint_left.mp (standardInterval_disjoint (fun e ↦ h (congrArg Sum.inr e)) _) hi.1 hj.1

/-- The planar embedded elementary coupon of any arity, before its morphism is assigned. -/
def surface {k l : ℕ} (dir : Fin k ⊕ Fin l → Base) : RibbonSurface k l where
  toRibbonPieces := pieces dir
  arity _ := slotCount k l
  ends := ends k l
  interval _ := slot k l
  ordered _ e _ _ := slot_ordered k l e
  base_eq b e := by
    change Fin (k+l) at b
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective b
    simp only [pieces,Equiv.symm_apply_apply,ends_apply]
    rcases a with i|j <;> cases e
    · exact box_base i .bottom .bottom
    · exact (box_base i .bottom .top).trans (slot_image k l .bottom i).symm
    · exact (box_base j .top .bottom).trans (slot_image k l .top j).symm
    · exact box_base j .top .top
  disjoint_bands := by
    intro a b h
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective b
    rw [band_at,band_at]
    exact box_support_disjoint (fun e ↦ h (congrArg finSumFinEquiv e))
  disjoint_annuli i := i.elim0
  disjoint_coupons := fun i j h ↦ (h (Subsingleton.elim (α := Fin 1) i j)).elim
  band_annulus _ a := a.elim0
  coupon_annulus _ a := a.elim0
  band_coupon b q p := by
    change Fin (k+l) at b
    change Fin 1 at q
    have eq : q = 0 := Subsingleton.elim _ _
    subst q
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective b
    simp only [pieces,Equiv.symm_apply_apply,ends_apply]
    cases a with
    | inl i =>
      simp only [boxes]
      apply (band_contact .bottom (k := k) (l := l) i p).trans
      constructor
      · intro h
        exact ⟨.top,.bottom,i,rfl,by rwa [box_base i .bottom .top]⟩
      · rintro ⟨e,side,j,hj,he⟩
        cases e
        · cases hj
        · exact (box_base i .bottom .top ▸ he)
    | inr j =>
      simp only [boxes]
      apply (band_contact .top (k := k) (l := l) j p).trans
      constructor
      · intro h
        exact ⟨.bottom,.top,j,rfl,by rwa [box_base j .top .bottom]⟩
      · rintro ⟨e,side,i,hi,he⟩
        cases e
        · exact (box_base j .top .bottom ▸ he)
        · cases hi
  in_slab p h := by
    obtain ⟨i,hi⟩ | hq := (mem_pieces_iff dir p).1 h
    · rcases i with i|j
      · have hh := ((box_support i .bottom p).1 hi).2
        exact ⟨hh.1,hh.2.trans (by norm_num [bandBox])⟩
      · have hh := ((box_support j .top p).1 hi).2
        exact ⟨le_trans (by norm_num [bandBox]) hh.1,hh.2⟩
    · have hh := ((mem_couponBox k l p).1 hq).2.2
      exact ⟨(by norm_num : (0:ℝ) ≤ 1/3).trans hh.1,hh.2.trans (by norm_num)⟩
  smooth_seams p _ := by
    refine ⟨univ,transverseCoord,isOpen_univ,trivial,transverseCoord.contDiff,?_,?_⟩
    · rw [transverseCoord.hasFDerivAt.fderiv]
      intro h
      have h' := DFunLike.congr_fun h (0,1,0)
      norm_num [transverseCoord] at h'
    · rintro x ⟨_,hx⟩
      obtain ⟨a,ha⟩ | hq := (mem_pieces_iff dir x).1 hx
      · exact (((boxes a).mem_support_iff x).1 ha).2.1
      · exact ((mem_couponBox _ _ x).1 hq).2.1
  orientation := by
    exact ⟨fun _ ↦ (0,-1,0),continuousOn_const,fun b ↦ (boxes (finSumFinEquiv.symm b)).positivelyOriented,
      fun a ↦ a.elim0,fun _ ↦ (couponBox k l).positivelyOriented,fun _ _ _ ↦ by norm_num [orientedVolume]⟩
  collars := by
    refine ⟨1/4,by norm_num,by norm_num,fun p hz ↦ ?_,fun p hz ↦ ?_⟩ <;> rw [mem_pieces_iff]
    · constructor
      · rintro (⟨(i|j),hb⟩|hq)
        · exact ⟨i,((box_support i .bottom p).1 hb).1⟩
        · have h : 2/3 ≤ p.2.2 := ((box_support j .top p).1 hb).2.1
          linarith [hz.2]
        · linarith [((mem_couponBox k l p).1 hq).2.2.1,hz.2]
      · rintro ⟨i,hi⟩
        exact Or.inl ⟨.inl i,(box_support i .bottom p).2 ⟨hi,hz.1,by change p.2.2 ≤ 1/3; linarith [hz.2]⟩⟩
    · constructor
      · rintro (⟨(i|j),hb⟩|hq)
        · have h : p.2.2 ≤ 1/3 := ((box_support i .bottom p).1 hb).2.2
          linarith [hz.1]
        · exact ⟨j,((box_support j .top p).1 hb).1⟩
        · linarith [((mem_couponBox k l p).1 hq).2.2.2,hz.1]
      · rintro ⟨j,hj⟩
        exact Or.inl ⟨.inr j,(box_support j .top p).2 ⟨hj,by change 2/3 ≤ p.2.2; linarith [hz.1],hz.2⟩⟩


variable {C : Type*}

/-- Signed labels of the incoming and outgoing pieces, indexed before finite reindexing. -/
def labels (s t : List (SignedColor C)) : Fin s.length ⊕ Fin t.length → SignedColor C
  | .inl i => s[i]
  | .inr j => t[j]

/-- The geometry with core directions prescribed at each boundary slot. -/
def directedSurface (s t : List (SignedColor C)) : RibbonSurface s.length t.length :=
  surface (strandStart ∘ labels s t)

def bandColor (s t : List (SignedColor C)) (b : Fin (s.length+t.length)) : C :=
  strandColor (labels s t (finSumFinEquiv.symm b))

theorem directed_end {s t : List (SignedColor C)} (a : Fin s.length ⊕ Fin t.length) (e : Base) :
    (directedSurface s t).ends.symm (sumEnds s.length t.length (a,e)) = (finSumFinEquiv a,e) :=
  (directedSurface s t).ends.symm_apply_eq.mpr (ends_apply a e).symm

theorem signed_at {s t : List (SignedColor C)} (a : Fin s.length ⊕ Fin t.length) (e : Base) :
    (directedSurface s t).signedColor (bandColor s t) (sumEnds s.length t.length (a,e)) =
      labels s t a := by
  unfold RibbonSurface.signedColor
  rw [directed_end]
  cases a with
  | inl i =>
    cases e <;> simp only [sumEnds, Equiv.coe_fn_mk,directedSurface,surface,pieces,
      bandColor,Equiv.symm_apply_apply,Function.comp_apply,labels] <;> cases s[i] <;> rfl
  | inr j =>
    cases e <;> simp only [sumEnds, Equiv.coe_fn_mk,directedSurface,surface,pieces,
      bandColor,Equiv.symm_apply_apply,Function.comp_apply,labels] <;> cases t[j] <;> rfl

theorem lowerColors (s t : List (SignedColor C)) (q : Fin 1) :
    (directedSurface s t).couponBoundary (bandColor s t) q .bottom = s := by
  obtain rfl : q = 0 := Subsingleton.elim _ _
  unfold RibbonSurface.couponBoundary
  convert @List.ofFn_getElem _ s using 1
  apply congrArg List.ofFn
  funext i
  exact signed_at (.inl i) .top

theorem upperColors (s t : List (SignedColor C)) (q : Fin 1) :
    (directedSurface s t).couponBoundary (bandColor s t) q .top = t := by
  obtain rfl : q = 0 := Subsingleton.elim _ _
  unfold RibbonSurface.couponBoundary
  convert @List.ofFn_getElem _ t using 1
  apply congrArg List.ofFn
  funext j
  exact signed_at (.inr j) .bottom

variable [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The embedded elementary `v`-colored graph of I.2.2 for an arbitrary coupon color. -/
def coloredSurface (s t : List (SignedColor C)) (f : boundaryObject s ⟶ boundaryObject t) :
    ColoredRibbonSurface C s t where
  surface := directedSurface s t
  bandColor := bandColor s t
  annulusColor := Fin.elim0
  input_colors i := signed_at (.inl i) .bottom
  output_colors i := signed_at (.inr i) .top
  couponColor q := eqToHom (congrArg boundaryObject (lowerColors s t q)) ≫ f ≫
    eqToHom (congrArg boundaryObject (upperColors s t q).symm)


end ElementaryCoupon

end

end Turaev94.RibbonGraphs
