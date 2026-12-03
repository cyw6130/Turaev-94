/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Shear

/-!
# The embedded pieces of a juxtaposed ribbon surface

The two lists of directed pieces concatenate. Their incidence bijections
transport exterior and coupon ports into the combined graph. Smoothness and
orientation follow from the disjointness of the two sheared compact surfaces.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

noncomputable section

namespace LateralPlacement

variable (G : RibbonSurface k l) (H : RibbonSurface k' l')

/-- Ordered coupon arities of the concatenated lists of pieces. -/
def combinedArity : Fin (G.coupons+H.coupons) → Base → ℕ := Fin.addCases G.arity H.arity

def leftPort : Port k l G.coupons G.arity →
    Port (k+k') (l+l') (G.coupons+H.coupons) (combinedArity G H)
  | .input i => .input (i.castAdd k')
  | .output i => .output (i.castAdd l')
  | .coupon q e i => .coupon (q.castAdd H.coupons) e (Fin.cast (by simp [combinedArity]) i)

def rightPort : Port k' l' H.coupons H.arity →
    Port (k+k') (l+l') (G.coupons+H.coupons) (combinedArity G H)
  | .input i => .input (Fin.natAdd k i)
  | .output i => .output (Fin.natAdd l i)
  | .coupon q e i => .coupon (Fin.natAdd G.coupons q) e (Fin.cast (by simp [combinedArity]) i)

/-- A port on the juxtaposition belongs to the same summand as its boundary or coupon slot. -/
def portEquiv : Port k l G.coupons G.arity ⊕ Port k' l' H.coupons H.arity ≃
    Port (k+k') (l+l') (G.coupons+H.coupons) (combinedArity G H) where
  toFun := Sum.elim (leftPort G H) (rightPort G H)
  invFun
    | .input i => Fin.addCases (fun i ↦ .inl (.input i)) (fun i ↦ .inr (.input i)) i
    | .output i => Fin.addCases (fun i ↦ .inl (.output i)) (fun i ↦ .inr (.output i)) i
    | .coupon q e i => Fin.addCases (motive := fun q ↦ Fin (combinedArity G H q e) → _)
      (fun q i ↦ .inl (.coupon q e (Fin.cast (by simp [combinedArity]) i)))
      (fun q i ↦ .inr (.coupon q e (Fin.cast (by simp [combinedArity]) i))) q i
  left_inv := by
    rintro (p|p) <;> cases p <;> simp [leftPort,rightPort]
  right_inv := by
    intro p
    cases p with
    | input i => induction i using Fin.addCases <;> simp [leftPort,rightPort]
    | output i => induction i using Fin.addCases <;> simp [leftPort,rightPort]
    | coupon q e i => induction q using Fin.addCases <;> simp [leftPort,rightPort]

/-- The actual incidence bijection on the juxtaposed bands and their endpoints. -/
def combinedEnds : Fin (G.bands+H.bands) × Base ≃
    Port (k+k') (l+l') (G.coupons+H.coupons) (combinedArity G H) :=
  (finSumFinEquiv.symm.prodCongr (Equiv.refl _)).trans <|
    (Equiv.sumProdDistrib _ _ _).trans ((G.ends.sumCongr H.ends).trans (portEquiv G H))

@[simp] theorem combinedEnds_left (b : Fin G.bands) (e : Base) :
    combinedEnds G H (b.castAdd H.bands,e) = leftPort G H (G.ends (b,e)) := by
  simp [combinedEnds, portEquiv]

@[simp] theorem combinedEnds_right (b : Fin H.bands) (e : Base) :
    combinedEnds G H (Fin.natAdd G.bands b,e) = rightPort G H (H.ends (b,e)) := by
  simp [combinedEnds, portEquiv]

/-- The intervals in the coupon charts keep their original parameter coordinates. -/
def combinedInterval (q : Fin (G.coupons+H.coupons)) (e : Base) :
    Fin (combinedArity G H q e) → AttachmentInterval :=
  Fin.addCases (motive := fun q ↦ Fin (combinedArity G H q e) → AttachmentInterval)
    (fun q i ↦ G.interval q e (Fin.cast (by simp [combinedArity]) i))
    (fun q i ↦ H.interval q e (Fin.cast (by simp [combinedArity]) i)) q

theorem combinedInterval_ordered (q : Fin (G.coupons+H.coupons)) (e : Base)
    (i j : Fin (combinedArity G H q e)) (h : i < j) :
    (combinedInterval G H q e i).right < (combinedInterval G H q e j).left := by
  induction q using Fin.addCases with
  | left q => simpa [combinedInterval] using G.ordered q e _ _ h
  | right q => simpa [combinedInterval] using H.ordered q e _ _ h

variable {G : RibbonSurface k l} {H : RibbonSurface k' l'} (P : LateralPlacement G H)

/-- The three lists of pieces with their spatial charts sheared to opposite sides. -/
def combinedPieces : RibbonPieces where
  bands := G.bands + H.bands
  annuli := G.annuli + H.annuli
  coupons := G.coupons + H.coupons
  band := Fin.addCases (fun i ↦ (G.band i).shear P.left_smooth) (fun j ↦ (H.band j).shear P.right_smooth)
  annulus := Fin.addCases (fun i ↦ (G.annulus i).shear P.left_smooth) (fun j ↦ (H.annulus j).shear P.right_smooth)
  coupon := Fin.addCases (fun i ↦ (G.coupon i).shear P.left_smooth) (fun j ↦ (H.coupon j).shear P.right_smooth)

theorem union_fin_append {α : Type*} (A : Fin n → Set α) (B : Fin m → Set α) :
    (⋃ i : Fin (n+m), Fin.addCases A B i) = (⋃ i, A i) ∪ (⋃ j, B j) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simpa using hi⟩
    | right j => exact Or.inr ⟨j,by simpa using hi⟩
  · rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · exact ⟨i.castAdd m,by simpa using hi⟩
    · exact ⟨Fin.natAdd n j,by simpa using hj⟩

theorem combined_band_support (i : Fin (G.bands+H.bands)) :
    (P.combinedPieces.band i).support = Fin.addCases
      (fun b ↦ lateralShift P.leftShift '' (G.band b).support)
      (fun b ↦ lateralShift P.rightShift '' (H.band b).support) i := by
  induction i using Fin.addCases <;> simp [combinedPieces,Band.shear,Rectangle.shear]

theorem combined_annulus_support (i : Fin (G.annuli+H.annuli)) :
    (P.combinedPieces.annulus i).support = Fin.addCases
      (fun a ↦ lateralShift P.leftShift '' (G.annulus a).support)
      (fun a ↦ lateralShift P.rightShift '' (H.annulus a).support) i := by
  induction i using Fin.addCases <;> simp [combinedPieces,Annulus.shear]

theorem combined_coupon_support (i : Fin (G.coupons+H.coupons)) :
    (P.combinedPieces.coupon i).support = Fin.addCases
      (fun b ↦ lateralShift P.leftShift '' (G.coupon b).support)
      (fun b ↦ lateralShift P.rightShift '' (H.coupon b).support) i := by
  induction i using Fin.addCases <;> simp [combinedPieces,Coupon.shear,Rectangle.shear]

theorem combinedPieces_support : P.combinedPieces.support = P.support := by
  change ((⋃ b : Fin (G.bands+H.bands), (P.combinedPieces.band b).support) ∪
    (⋃ a : Fin (G.annuli+H.annuli), (P.combinedPieces.annulus a).support)) ∪
    (⋃ q : Fin (G.coupons+H.coupons), (P.combinedPieces.coupon q).support) = _
  simp only [combined_band_support,combined_annulus_support,combined_coupon_support,union_fin_append,
    support,RibbonPieces.support,image_union,image_iUnion]
  ac_rfl

end LateralPlacement

theorem RibbonPieces.band_subset (P : RibbonPieces) (b : Fin P.bands) : (P.band b).support ⊆ P.support :=
  fun _ h ↦ Or.inl (Or.inl (mem_iUnion.mpr ⟨b,h⟩))

theorem RibbonPieces.annulus_subset (P : RibbonPieces) (a : Fin P.annuli) : (P.annulus a).support ⊆ P.support :=
  fun _ h ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨a,h⟩))

theorem RibbonPieces.coupon_subset (P : RibbonPieces) (q : Fin P.coupons) : (P.coupon q).support ⊆ P.support :=
  fun _ h ↦ Or.inr (mem_iUnion.mpr ⟨q,h⟩)

namespace LateralPlacement

variable {G : RibbonSurface k l} {H : RibbonSurface k' l'} (P : LateralPlacement G H)

theorem disjoint_sides {A B : Set Space} (hA : A ⊆ G.support) (hB : B ⊆ H.support) :
    Disjoint (lateralShift P.leftShift '' A) (lateralShift P.rightShift '' B) :=
  P.disjoint.mono (image_mono hA) (image_mono hB)

theorem disjoint_same_kind (A : Fin n → Set Space) (B : Fin m → Set Space) (hA : ∀ i, A i ⊆ G.support)
    (hB : ∀ i, B i ⊆ H.support) (da : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (db : Pairwise (fun i j ↦ Disjoint (B i) (B j))) :
    let S : Fin (n+m) → Set Space := Fin.addCases (fun b ↦ lateralShift P.leftShift '' A b) (fun b ↦ lateralShift P.rightShift '' B b)
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
  dsimp only
  intro i j h
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simpa using disjoint_image_of_injective (lateralShift_leftInverse _).injective
        (da (fun eq ↦ h (congrArg (Fin.castAdd m) eq)))
    | right j => simpa using P.disjoint_sides (hA i) (hB j)
  | right i =>
    induction j using Fin.addCases with
    | left j => simpa using (P.disjoint_sides (hA j) (hB i)).symm
    | right j =>
      simpa using disjoint_image_of_injective (lateralShift_leftInverse _).injective
        (db (fun eq ↦ h (congrArg (Fin.natAdd n) eq)))

theorem disjoint_other_kind (A : Fin n → Set Space) (B : Fin m → Set Space)
    (A' : Fin n' → Set Space) (B' : Fin m' → Set Space) (hA : ∀ i, A i ⊆ G.support)
    (hB : ∀ i, B i ⊆ H.support) (hA' : ∀ i, A' i ⊆ G.support) (hB' : ∀ i, B' i ⊆ H.support)
    (da : ∀ i j, Disjoint (A i) (A' j)) (db : ∀ i j, Disjoint (B i) (B' j))
    (i : Fin (n+m)) (j : Fin (n'+m')) :
    Disjoint (Fin.addCases (motive := fun _ ↦ Set Space) (fun b ↦ lateralShift P.leftShift '' A b) (fun b ↦ lateralShift P.rightShift '' B b) i)
      (Fin.addCases (motive := fun _ ↦ Set Space) (fun b ↦ lateralShift P.leftShift '' A' b) (fun b ↦ lateralShift P.rightShift '' B' b) j) := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa using disjoint_image_of_injective (lateralShift_leftInverse _).injective (da i j)
    | right j => simpa using P.disjoint_sides (hA i) (hB' j)
  | right i =>
    induction j using Fin.addCases with
    | left j => simpa using (P.disjoint_sides (hA' j) (hB i)).symm
    | right j => simpa using disjoint_image_of_injective (lateralShift_leftInverse _).injective (db i j)

/-- Full geometric base determined by an exterior port or a coupon slot. -/
def portBase (B : RibbonPieces) (ar : Fin B.coupons → Base → ℕ)
    (ints : (q : Fin B.coupons) → (e : Base) → Fin (ar q e) → AttachmentInterval) :
    Port k l B.coupons ar → Set Space
  | .input i => standardInterval i 0
  | .output i => standardInterval i 1
  | .coupon q e i => (fun t ↦ (B.coupon q).param (t,e.coordinate)) '' Icc (ints q e i).left (ints q e i).right

theorem image_standardInterval {a : ℝ → ℝ} {z : ℝ} (m : ℕ) (ha : a z = m)
    {i : Fin n} {j : Fin n'} (hij : j.val = m + i.val) :
    lateralShift a '' standardInterval i z = standardInterval j z := by
  ext ⟨x,y,t⟩
  rw [mem_shifted_image]
  by_cases ht : t = z
  · subst t
    simp only [standardInterval,mem_ofPred_eq,mem_Icc,ha,hij,Nat.cast_add,and_true,and_congr_left_iff]
    intro _
    constructor <;> rintro ⟨lo,hi⟩ <;> constructor <;> linarith
  · simp [standardInterval,ht]

theorem boundary_shears (P : LateralPlacement G H) :
    P.leftShift 0 = 0 ∧ P.leftShift 1 = 0 ∧ P.rightShift 0 = k ∧ P.rightShift 1 = l := by
  obtain ⟨d,hd,h₀,h₁⟩ := P.collars
  have lo := h₀ 0 ⟨le_rfl,hd.le⟩
  have hi := h₁ 1 ⟨by linarith,le_rfl⟩
  exact ⟨lo.1,hi.1,lo.2,hi.2⟩

theorem portBase_left (I : Port k l G.coupons G.arity) :
    portBase P.combinedPieces (combinedArity G H) (combinedInterval G H) (leftPort G H I) =
      lateralShift P.leftShift '' portBase G.toRibbonPieces G.arity G.interval I := by
  cases I with
  | input i => exact (image_standardInterval 0 (by simpa using P.boundary_shears.1) (by simp)).symm
  | output i => exact (image_standardInterval 0 (by simpa using P.boundary_shears.2.1) (by simp)).symm
  | coupon q e i =>
    simp only [portBase,leftPort,combinedInterval,combinedPieces,Fin.addCases_left]
    exact (image_image (lateralShift P.leftShift) (fun t ↦ (G.coupon q).param (t,e.coordinate)) _).symm

theorem portBase_right (I : Port k' l' H.coupons H.arity) :
    portBase P.combinedPieces (combinedArity G H) (combinedInterval G H) (rightPort G H I) =
      lateralShift P.rightShift '' portBase H.toRibbonPieces H.arity H.interval I := by
  cases I with
  | input i => exact (image_standardInterval k P.boundary_shears.2.2.1 rfl).symm
  | output i => exact (image_standardInterval l P.boundary_shears.2.2.2 rfl).symm
  | coupon q e i =>
    simp only [portBase,rightPort,combinedInterval,combinedPieces,Fin.addCases_right]
    exact (image_image (lateralShift P.rightShift) (fun t ↦ (H.coupon q).param (t,e.coordinate)) _).symm

theorem band_base_eq (b : Fin (G.bands+H.bands)) (e : Base) :
    (P.combinedPieces.band b).base e = portBase P.combinedPieces (combinedArity G H)
      (combinedInterval G H) (combinedEnds G H (b,e)) := by
  induction b using Fin.addCases with
  | left b =>
    rw [combinedEnds_left,portBase_left]
    simp only [combinedPieces,Fin.addCases_left,Band.shear,Rectangle.shear,SmoothPatch.shear_base]
    apply congrArg (lateralShift P.leftShift '' ·)
    rw [G.base_eq]
    cases G.ends (b,e) <;> rfl
  | right b =>
    rw [combinedEnds_right,portBase_right]
    simp only [combinedPieces,Fin.addCases_right,Band.shear,Rectangle.shear,SmoothPatch.shear_base]
    apply congrArg (lateralShift P.rightShift '' ·)
    rw [H.base_eq]
    cases H.ends (b,e) <;> rfl

def onCoupon {ar : Fin c → Base → ℕ} (q : Fin c) : Port k l c ar → Prop
  | .coupon d _ _ => d = q
  | _ => False

theorem onCoupon_iff {ar : Fin c → Base → ℕ} (q : Fin c) (p : Port k l c ar) :
    onCoupon q p ↔ ∃ (e : Base) (i : Fin (ar q e)), p = .coupon q e i := by
  cases p with
  | input i => simp [onCoupon]
  | output i => simp [onCoupon]
  | coupon d e i =>
    constructor
    · rintro rfl
      exact ⟨_,_,rfl⟩
    · rintro ⟨_,_,h⟩
      cases h
      rfl

theorem contact_of_surface (K : RibbonSurface k l) (b : Fin K.bands) (q : Fin K.coupons) (p : Space) :
    p ∈ (K.band b).support ∩ (K.coupon q).support ↔
      ∃ e, onCoupon q (K.ends (b,e)) ∧ p ∈ (K.band b).base e := by
  rw [K.band_coupon]
  constructor
  · rintro ⟨e,d,i,h,hp⟩
    exact ⟨e,(onCoupon_iff ..).2 ⟨d,i,h⟩,hp⟩
  · rintro ⟨e,h,hp⟩
    obtain ⟨d,i,he⟩ := (onCoupon_iff ..).1 h
    exact ⟨e,d,i,he,hp⟩

@[simp] theorem onCoupon_left_left (q : Fin G.coupons) (I : Port k l G.coupons G.arity) :
    onCoupon (q.castAdd H.coupons) (leftPort G H I) ↔ onCoupon q I := by cases I <;> simp [leftPort,onCoupon]

@[simp] theorem onCoupon_right_right (q : Fin H.coupons) (I : Port k' l' H.coupons H.arity) :
    onCoupon (Fin.natAdd G.coupons q) (rightPort G H I) ↔ onCoupon q I := by cases I <;> simp [rightPort,onCoupon]

@[simp] theorem onCoupon_left_right (q : Fin H.coupons) (I : Port k l G.coupons G.arity) :
    ¬onCoupon (Fin.natAdd G.coupons q) (leftPort G H I) := by
  cases I <;> simp [leftPort,onCoupon,Fin.ext_iff]
  omega

@[simp] theorem onCoupon_right_left (q : Fin G.coupons) (I : Port k' l' H.coupons H.arity) :
    ¬onCoupon (q.castAdd H.coupons) (rightPort G H I) := by
  cases I <;> simp [rightPort,onCoupon,Fin.ext_iff]
  omega

theorem contact_in_image (K : RibbonSurface k l) (f : ℝ → ℝ)
    (b : Fin K.bands) (q : Fin K.coupons) (p : Space) :
    p ∈ (lateralShift f '' (K.band b).support) ∩ (lateralShift f '' (K.coupon q).support) ↔
      ∃ e, onCoupon q (K.ends (b,e)) ∧ p ∈ lateralShift f '' (K.band b).base e := by
  rw [← image_inter (lateralShift_leftInverse f).injective]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨e,hi,hp⟩ := (contact_of_surface K b q x).1 h
    exact ⟨e,hi,mem_image_of_mem _ hp⟩
  · rintro ⟨e,hi,x,hp,rfl⟩
    exact mem_image_of_mem _ ((contact_of_surface K b q x).2 ⟨e,hi,hp⟩)

theorem combined_contact (b : Fin (G.bands+H.bands)) (q : Fin (G.coupons+H.coupons)) (p : Space) :
    p ∈ (P.combinedPieces.band b).support ∩ (P.combinedPieces.coupon q).support ↔
    ∃ e side i, combinedEnds G H (b,e) = .coupon q side i ∧ p ∈ (P.combinedPieces.band b).base e := by
  have h : p ∈ (P.combinedPieces.band b).support ∩ (P.combinedPieces.coupon q).support ↔
      ∃ e, onCoupon q (combinedEnds G H (b,e)) ∧ p ∈ (P.combinedPieces.band b).base e := by
    rw [combined_band_support,combined_coupon_support]
    induction b using Fin.addCases with
    | left b =>
      induction q using Fin.addCases with
      | left q =>
        simpa [combinedPieces,Band.shear,Rectangle.shear] using contact_in_image G P.leftShift b q p
      | right q =>
        simp only [Fin.addCases_left,Fin.addCases_right,combinedEnds_left,onCoupon_left_right,false_and,exists_false,iff_false]
        exact fun h ↦ disjoint_left.mp (P.disjoint_sides (G.band_subset b) (H.coupon_subset q)) h.1 h.2
    | right b =>
      induction q using Fin.addCases with
      | left q =>
        simp only [Fin.addCases_left,Fin.addCases_right,combinedEnds_right,onCoupon_right_left,false_and,exists_false,iff_false]
        exact fun h ↦ disjoint_left.mp (P.disjoint_sides (G.coupon_subset q) (H.band_subset b)) h.2 h.1
      | right q =>
        simpa [combinedPieces,Band.shear,Rectangle.shear] using contact_in_image H P.rightShift b q p
  rw [h]
  constructor
  · rintro ⟨e,hq,hp⟩
    obtain ⟨side,i,hi⟩ := (onCoupon_iff ..).1 hq
    exact ⟨e,side,i,hi,hp⟩
  · rintro ⟨e,side,i,hi,hp⟩
    exact ⟨e,(onCoupon_iff ..).2 ⟨side,i,hi⟩,hp⟩

theorem smooth_orientation :
    ∃ v : Space → Space, ContinuousOn v P.combinedPieces.support ∧
      (∀ b, (P.combinedPieces.band b).positivelyOriented v) ∧
      (∀ a, (P.combinedPieces.annulus a).positivelyOriented v) ∧
      (∀ q, (P.combinedPieces.coupon q).positivelyOriented v) ∧
      ∀ p ∈ P.combinedPieces.support, p.2.2 = 0 ∨ p.2.2 = 1 →
        0 < orientedVolume (1,0,0) (0,0,1) (v p) := by
  classical
  obtain ⟨g,hg,bg,ag,cg,vg⟩ := G.orientation
  obtain ⟨h,hh,bh,ah,ch,vh⟩ := H.orientation
  let A := lateralShift P.leftShift '' G.support
  let B := lateralShift P.rightShift '' H.support
  let v : Space → Space := fun x ↦ if x ∈ A then shearField P.leftShift g x else shearField P.rightShift h x
  have left : ∀ x ∈ A, v x = shearField P.leftShift g x := fun x hx ↦ ite_eq_left hx
  have right : ∀ x ∈ B, v x = shearField P.rightShift h x := fun x hx ↦
    ite_eq_right (fun ha ↦ disjoint_left.mp P.disjoint ha hx)
  have hl (K : SmoothPatch) (hK : K.support ⊆ G.support) (ho : K.positivelyOriented g) :
      (K.shear P.left_smooth).positivelyOriented v := by
    intro p hp
    change 0 < orientedVolume _ _ (v (lateralShift P.leftShift (K.param p)))
    rw [left _ (mem_image_of_mem _ (hK (mem_image_of_mem _ hp)))]
    exact K.positivelyOriented_shear P.left_smooth ho p hp
  have hr (K : SmoothPatch) (hK : K.support ⊆ H.support) (ho : K.positivelyOriented h) :
      (K.shear P.right_smooth).positivelyOriented v := by
    intro p hp
    change 0 < orientedVolume _ _ (v (lateralShift P.rightShift (K.param p)))
    rw [right _ (mem_image_of_mem _ (hK (mem_image_of_mem _ hp)))]
    exact K.positivelyOriented_shear P.right_smooth ho p hp
  refine ⟨v,?_,?_,?_,?_,?_⟩
  · rw [combinedPieces_support]
    exact ((shearField_continuousOn P.left_smooth hg).congr left).union_of_isClosed
      ((shearField_continuousOn P.right_smooth hh).congr right)
      (G.isCompact.image (contDiff_lateralShift P.left_smooth).continuous).isClosed
      (H.isCompact.image (contDiff_lateralShift P.right_smooth).continuous).isClosed
  · intro b
    induction b using Fin.addCases with
    | left b => simpa [combinedPieces,Band.shear,Rectangle.shear] using hl _ (G.band_subset b) (bg b)
    | right b => simpa [combinedPieces,Band.shear,Rectangle.shear] using hr _ (H.band_subset b) (bh b)
  · intro a
    induction a using Fin.addCases with
    | left a => simpa [combinedPieces,Annulus.shear] using hl _ (G.annulus_subset a) (ag a)
    | right a => simpa [combinedPieces,Annulus.shear] using hr _ (H.annulus_subset a) (ah a)
  · intro q
    induction q using Fin.addCases with
    | left q => simpa [combinedPieces,Coupon.shear,Rectangle.shear] using hl _ (G.coupon_subset q) (cg q)
    | right q => simpa [combinedPieces,Coupon.shear,Rectangle.shear] using hr _ (H.coupon_subset q) (ch q)
  · rw [combinedPieces_support]
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) hz
    · rw [left _ (mem_image_of_mem _ hx)]
      simpa only [shearField,lateralShift_leftInverse P.leftShift x,orientedVolume,shearLinear_apply,zero_mul,one_mul,sub_zero,add_zero]
        using vg x hx hz
    · rw [right _ (mem_image_of_mem _ hx)]
      simpa only [shearField,lateralShift_leftInverse P.rightShift x,orientedVolume,shearLinear_apply,zero_mul,one_mul,sub_zero,add_zero]
        using vh x hx hz

/-- The genuine uncolored ribbon graph of the side-by-side placement. -/
def surface : RibbonSurface (k+k') (l+l') where
  toRibbonPieces := P.combinedPieces
  arity := combinedArity G H
  ends := combinedEnds G H
  interval := combinedInterval G H
  ordered := combinedInterval_ordered G H
  base_eq b e := by
    have hn := P.band_base_eq b e
    dsimp only [combinedPieces] at hn ⊢
    cases h : combinedEnds G H (b,e) <;> rw [h] at hn <;> exact hn
  disjoint_bands i j h := by
    dsimp only
    rw [P.combined_band_support i,P.combined_band_support j]
    exact P.disjoint_same_kind _ _ G.band_subset H.band_subset G.disjoint_bands H.disjoint_bands h
  disjoint_annuli i j h := by
    dsimp only
    rw [P.combined_annulus_support i,P.combined_annulus_support j]
    exact P.disjoint_same_kind _ _ G.annulus_subset H.annulus_subset G.disjoint_annuli H.disjoint_annuli h
  disjoint_coupons i j h := by
    dsimp only
    rw [P.combined_coupon_support i,P.combined_coupon_support j]
    exact P.disjoint_same_kind _ _ G.coupon_subset H.coupon_subset G.disjoint_coupons H.disjoint_coupons h
  band_annulus i j := by
    rw [P.combined_band_support i,P.combined_annulus_support j]
    exact P.disjoint_other_kind _ _ _ _ G.band_subset H.band_subset G.annulus_subset H.annulus_subset
      G.band_annulus H.band_annulus i j
  coupon_annulus i j := by
    rw [P.combined_coupon_support i,P.combined_annulus_support j]
    exact P.disjoint_other_kind _ _ _ _ G.coupon_subset H.coupon_subset G.annulus_subset H.annulus_subset
      G.coupon_annulus H.coupon_annulus i j
  band_coupon := P.combined_contact
  in_slab := by
    rw [combinedPieces_support]
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact G.in_slab x hx
    · exact H.in_slab x hx
  smooth_seams := by rw [combinedPieces_support]; exact P.locally_regular
  orientation := P.smooth_orientation
  collars := by
    rw [combinedPieces_support]
    obtain ⟨d,hd,hd',lo,hi⟩ := P.support_collars
    exact ⟨d,hd,hd',fun p ↦ lo p.1 p.2.1 p.2.2,fun p ↦ hi p.1 p.2.1 p.2.2⟩

end LateralPlacement

end

end Turaev94.RibbonGraphs
