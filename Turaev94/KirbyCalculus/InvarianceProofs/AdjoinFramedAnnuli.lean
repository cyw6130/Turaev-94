/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.ColoredPresentation
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularSurface
import Turaev94.KirbyCalculus.InvarianceProofs.AnnularOrientation
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Adjoining disjoint embedded annuli to a colored graph

The surgery annuli keep their charts and colors. Disjointness of the compact
pieces lets their smooth local equations and orientations be used on the union.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function
open scoped ContDiff

namespace AdjoinedAnnuli

variable {m : ℕ}

private def withAnnuli (G : RibbonSurface 0 0) (A : Fin m → Annulus) : RibbonPieces :=
  { G.toRibbonPieces with
    annuli := G.annuli + m
    annulus := Sum.elim G.annulus A ∘ finSumFinEquiv.symm }

private def domain (G : RibbonSurface 0 0) (A : Fin m → Annulus) : Option (Fin m) → Set Space
  | none => G.support
  | some i => (A i).support

private theorem withAnnuli_support (G : RibbonSurface 0 0) (A : Fin m → Annulus) :
    (withAnnuli G A).support = ⋃ i, domain G A i := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ((hb | ha) | hc)
    · exact ⟨none,Or.inl (Or.inl hb)⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp ha
      obtain ⟨b|i,rfl⟩ := finSumFinEquiv.surjective a
      · exact ⟨none,G.annulus_subset b (by simpa [withAnnuli] using ha)⟩
      · exact ⟨some i,by simpa [domain,withAnnuli] using ha⟩
    · exact ⟨none,Or.inr hc⟩
  · rintro ⟨_|i,h⟩
    · rcases h with (hb | ha) | hc
      · exact Or.inl (Or.inl hb)
      · obtain ⟨a,ha⟩ := mem_iUnion.mp ha
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨finSumFinEquiv (.inl a),by simpa [withAnnuli] using ha⟩))
      · exact Or.inr hc
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨finSumFinEquiv (.inr i),by simpa [withAnnuli,domain] using h⟩))

private noncomputable def unionSurface (G : RibbonSurface 0 0) (A : Fin m → Annulus)
    (sep : Pairwise fun i j ↦ Disjoint (A i).support (A j).support)
    (outside : ∀ i, Disjoint (A i).support G.support)
    (inside : ∀ i p, p ∈ (A i).support → p.2.2 ∈ Ioo (0 : ℝ) 1) : RibbonSurface 0 0 := by
  classical
  let S := domain G A
  have closed (j) : IsClosed (S j) := by
    cases j with
    | none => exact G.isCompact.isClosed
    | some i => exact (A i).isCompact_support.isClosed
  have apart : Pairwise fun i j ↦ Disjoint (S i) (S j) := by
    rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · exact (outside j).symm
    · exact outside i
    · exact sep (fun h ↦ ne (congrArg some h))
  have heights {p : Space} (hp : p ∈ (withAnnuli G A).support) : p.2.2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨_|i,h⟩ := mem_iUnion.mp (withAnnuli_support G A ▸ hp)
    · have hz := G.in_slab p h
      refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
      · intro eq
        obtain ⟨b,e,_,⟨i,_⟩|⟨i,_⟩⟩ := G.exists_free_base h (Or.inl eq.symm) <;> exact i.elim0
      · intro eq
        obtain ⟨b,e,_,⟨i,_⟩|⟨i,_⟩⟩ := G.exists_free_base h (Or.inr eq) <;> exact i.elim0
    · exact inside i p h
  refine {
    toRibbonPieces := withAnnuli G A
    arity := G.arity
    ends := G.ends
    interval := G.interval
    ordered := G.ordered
    base_eq := G.base_eq
    disjoint_bands := G.disjoint_bands
    disjoint_coupons := G.disjoint_coupons
    band_coupon := G.band_coupon
    disjoint_annuli := ?_
    band_annulus := ?_
    coupon_annulus := ?_
    in_slab := fun _ h ↦ Ioo_subset_Icc_self (heights h)
    smooth_seams := ?_
    orientation := ?_
    collars := ?_ }
  · intro a b ne
    obtain ⟨a|i,rfl⟩ := finSumFinEquiv.surjective a <;>
      obtain ⟨b|j,rfl⟩ := finSumFinEquiv.surjective b <;> simp only [withAnnuli,
        comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact G.disjoint_annuli (fun h ↦ ne (h ▸ rfl))
    · exact (outside j).symm.mono_left (G.annulus_subset a)
    · exact (outside i).mono_right (G.annulus_subset b)
    · exact sep (fun h ↦ ne (h ▸ rfl))
  · intro b a
    obtain ⟨a|i,rfl⟩ := finSumFinEquiv.surjective a <;> simp only [withAnnuli,comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact G.band_annulus b a
    · exact (outside i).symm.mono_left (G.band_subset b)
  · intro q a
    obtain ⟨a|i,rfl⟩ := finSumFinEquiv.surjective a <;> simp only [withAnnuli,comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    · exact G.coupon_annulus q a
    · exact (outside i).symm.mono_left (G.coupon_subset q)
  · intro p hp
    rw [withAnnuli_support] at hp ⊢
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    obtain ⟨U,g,hU,hpU,hg,hd,level⟩ : ∃ U g, IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
        fderiv ℝ g p ≠ 0 ∧ ∀ x ∈ U ∩ S j, g x = (0 : ℝ) := by
      cases j with
      | none => exact G.smooth_seams p hj
      | some i => exact (A i).exists_regular_level hj
    let others := ⋃ k : {k // k ≠ j}, S k
    have hc : IsClosed others := isClosed_iUnion_of_finite fun k ↦ closed k.val
    refine ⟨U ∩ othersᶜ,g,hU.inter hc.isOpen_compl,⟨hpU,?_⟩,hg,hd,?_⟩
    · rintro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (apart k.property) hk hj
    · rintro x ⟨⟨hx,hout⟩,h⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases eq : k = j
      · exact level x ⟨hx,eq ▸ hk⟩
      · exact (hout (mem_iUnion.mpr ⟨⟨k,eq⟩,hk⟩)).elim
  · obtain ⟨v,hv,hb,ha,hq,_⟩ := G.orientation
    choose n hn hpos using fun i ↦ (A i).exists_positive_normal
    let N : Option (Fin m) → Space → Space := Option.elim' v n
    let w (p : Space) := if h : ∃ j, p ∈ S j then N h.choose p else 0
    have eq (j) : EqOn w (N j) (S j) := by
      intro p hp
      have h : ∃ k, p ∈ S k := ⟨j,hp⟩
      have idx : h.choose = j := by
        by_contra ne
        exact disjoint_left.mp (apart ne) h.choose_spec hp
      simp only [w,dite_eq_left h,idx]
    have inherits (B : SmoothPatch) (j) (sub : B.support ⊆ S j)
        (pos : B.positivelyOriented (N j)) : B.positivelyOriented w := fun u hu ↦ by
      rw [eq j (sub (mem_image_of_mem _ hu))]
      exact pos u hu
    refine ⟨w,?_,fun b ↦ inherits _ none (G.band_subset b) (hb b),?_,
      fun q ↦ inherits _ none (G.coupon_subset q) (hq q),?_⟩
    · rw [withAnnuli_support]
      apply (locallyFinite_of_finite S).continuousOn_iUnion closed
      intro j
      apply ContinuousOn.congr _ (eq j)
      cases j with
      | none => exact hv
      | some i => exact hn i
    · intro a
      obtain ⟨a|i,rfl⟩ := finSumFinEquiv.surjective a <;> simp only [withAnnuli,
        comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
      · exact inherits _ none (G.annulus_subset a) (ha a)
      · exact inherits _ (some i) Subset.rfl (hpos i)
    · intro p hp he
      exact (he.elim (heights hp).1.ne' (heights hp).2.ne).elim
  · let T := (withAnnuli G A).support
    by_cases h : T.Nonempty
    · have hc := (withAnnuli G A).isCompact_support
      have cont : ContinuousOn (fun p : Space ↦ p.2.2) T := continuous_snd.snd.continuousOn
      obtain ⟨p,hp,lo⟩ := hc.exists_isMinOn h cont
      obtain ⟨q,hq,hi⟩ := hc.exists_isMaxOn h cont
      let δ := min p.2.2 (1 - q.2.2) / 2
      have hpz := heights hp
      have hqz := heights hq
      have pos : 0 < δ := half_pos (lt_min hpz.1 (sub_pos.mpr hqz.2))
      have small : δ < p.2.2 ∧ δ < 1 - q.2.2 := by
        dsimp [δ]
        constructor <;> linarith [hpz.1,hqz.2,min_le_left p.2.2 (1 - q.2.2),min_le_right p.2.2 (1 - q.2.2)]
      refine ⟨δ,pos,?_,fun x hx ↦ ⟨fun hxT ↦ ?_,fun ⟨i,_⟩ ↦ i.elim0⟩,
        fun x hx ↦ ⟨fun hxT ↦ ?_,fun ⟨i,_⟩ ↦ i.elim0⟩⟩
      · dsimp [δ]
        linarith [hpz.2,min_le_left p.2.2 (1 - q.2.2)]
      · exact ((small.1.trans_le (show p.2.2 ≤ x.2.2 from lo hxT)).not_ge hx.2).elim
      · have := show x.2.2 ≤ q.2.2 from hi hxT
        have := hx.1
        exfalso
        linarith [small.2]
    · exact ⟨1/4,by norm_num,by norm_num,fun p _ ↦ ⟨fun hp ↦ (h ⟨p,hp⟩).elim,
        fun ⟨i,_⟩ ↦ i.elim0⟩,fun p _ ↦ ⟨fun hp ↦ (h ⟨p,hp⟩).elim,fun ⟨i,_⟩ ↦ i.elim0⟩⟩

/-- Adjoin the specified colored annuli in their actual positions in the complement
of the old graph. The new charts are preserved on their full parameter domains. -/
theorem exists_union {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (G : ColoredRibbonSurface C [] []) (A : Fin m → Annulus) (color : Fin m → C)
    (sep : Pairwise fun i j ↦ Disjoint (A i).support (A j).support)
    (outside : ∀ i, Disjoint (A i).support G.surface.support)
    (inside : ∀ i p, p ∈ (A i).support → p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (H : ColoredRibbonSurface C [] []) (parts : AdjoinedAnnuli G H m),
      ∀ i, let a := parts.annuli (.inr i)
        H.surface.annulus a = A i ∧ H.annulusColor a = color i := by
  let H : ColoredRibbonSurface C [] [] := {
    surface := unionSurface G.surface A sep outside inside
    bandColor := G.bandColor
    annulusColor := Sum.elim G.annulusColor color ∘ finSumFinEquiv.symm
    input_colors := G.input_colors
    output_colors := G.output_colors
    couponColor := G.couponColor }
  let parts : AdjoinedAnnuli G H m := {
    bands := Equiv.refl _
    coupons := Equiv.refl _
    annuli := finSumFinEquiv
    band_eq _ := rfl
    band_color _ := rfl
    coupon_eq _ := rfl
    coupon_ports _ _ := rfl
    coupon_boundary q e := by cases e <;> rfl
    coupon_color _ := HEq.rfl
    annulus_eq a := (congrArg (Sum.elim G.surface.annulus A)
      (finSumFinEquiv.symm_apply_apply (.inl a))).symm
    annulus_color a := (congrArg (Sum.elim G.annulusColor color)
      (finSumFinEquiv.symm_apply_apply (.inl a))).symm }
  exact ⟨H,parts,fun i ↦ ⟨congrArg (Sum.elim G.surface.annulus A)
    (finSumFinEquiv.symm_apply_apply (.inr i)),congrArg (Sum.elim G.annulusColor color)
    (finSumFinEquiv.symm_apply_apply (.inr i))⟩⟩

end AdjoinedAnnuli

end Turaev94.KirbyCalculus
