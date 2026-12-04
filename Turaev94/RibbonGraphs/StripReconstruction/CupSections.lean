/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Bend
public import Turaev94.RibbonGraphs.Juxtaposition
import Turaev94.RibbonGraphs.RealizationProofs.BandBases

/-!
# Horizontal sections of the generating cup

The literal cup has a horizontal section with at least three components.
Each section below the boundary of the quadratic cup is covered by two
connected arcs. This distinguishes the two full-width bands under ambient
maps which reparametrize height.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory

noncomputable section

namespace Bend

private theorem transition_bounds : 5/6 < Real.smoothTransition (3/4) ∧
    Real.smoothTransition (1/4) < 1/6 := by
  have big : 5 < Real.exp (8/3) := by
    rw [show (8/3:ℝ) = 4/3 + 4/3 by norm_num, Real.exp_add]
    nlinarith only [Real.add_one_le_exp (4/3),sq_nonneg (Real.exp (4/3) - 7/3)]
  have ratio : 5*Real.exp (-4) < Real.exp (-(4/3)) := by
    have h := mul_lt_mul_of_pos_right big (Real.exp_pos (-4))
    rwa [← Real.exp_add,show (8/3:ℝ) + -4 = -(4/3) by norm_num] at h
  norm_num [Real.smoothTransition,expNegInvGlue]
  constructor
  · apply (lt_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    linarith only [ratio]
  · apply (div_lt_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    linarith only [ratio]

private theorem mid_transition : Real.smoothTransition (1/2) = 1/2 := by
  unfold Real.smoothTransition
  rw [show (1-1/2:ℝ) = 1/2 by norm_num,← two_mul]
  field_simp [(expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1/2)).ne']

private theorem normalizer_gap : 175/192 < normalizer (7/32) ∧ 175/192 < normalizer (25/32) := by
  have lo := transition_bounds.1
  have hi := transition_bounds.2
  norm_num [normalizer,leftWeight,rightWeight,Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.one_of_one_le]
  constructor <;> linarith

private def sectionX (v : ℝ) := 3/2 + (9/80)*(2*v-1)/(v*(1-v))

private theorem notMem_section_gap {v : ℝ} (hv : v ∈ Ioo 0 1)
    (gap : 3/5 * (v*(1-v)) < (9/80)*normalizer v) (p : Space)
    (hx : p.1 = sectionX v) (hz : p.2.2 = 71/80) : p ∉ (cupBand .bottom).support := by
  rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
  change 3/2+1*scale (u,t)*dirX t = sectionX v at hx
  change 1+1*scale (u,t)*dirZ t = 71/80 at hz
  have hpos := scale_pos (t := t) hu
  have den := mul_pos hv.1 (sub_pos.mpr hv.2)
  unfold sectionX dirX at hx
  unfold dirZ at hz
  have xeq : scale (u,t)*(2*t-1) = (9/80)*(2*v-1)/(v*(1-v)) := by linarith only [hx]
  have cross := (eq_div_iff den.ne').mp xeq
  have fact : (t-v)*(t*v+(1-t)*(1-v)) = 0 := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination cross + (2*v-1)*hz
  have pos : 0 < t*v+(1-t)*(1-v) := by
    rcases (show 0 ≤ t from ht.1).eq_or_lt with h | h
    · rw [← h]; simpa only [zero_mul,sub_zero,one_mul,zero_add] using sub_pos.mpr hv.2
    · exact add_pos_of_pos_of_nonneg (mul_pos h hv.1) (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hv.2.le))
  obtain rfl := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right pos.ne')
  have height : scale (u,t)*(t*(1-t)) = 9/80 := by linarith only [hz]
  have sc : scale (u,t)*normalizer t = radial u := div_mul_cancel₀ _ (normalizer_pos t).ne'
  have rad : radial u ≤ 3/5 := by unfold radial; linarith only [hu.2]
  have hh := mul_le_mul_of_nonneg_right rad den.le
  rw [← sc] at hh
  nlinarith only [hh,gap,congrArg (· * normalizer t) height]

/-- Three ordered points of a single literal cup section, separated by two
vertical planes that miss this entire section. -/
theorem cup_section_gaps :
    (27/26,0,71/80) ∈ (cupBand .bottom).support ∧
    (3/2,0,71/80) ∈ (cupBand .bottom).support ∧
    (51/26,0,71/80) ∈ (cupBand .bottom).support ∧
    ∀ p ∈ (cupBand .bottom).support, p.2.2 = 71/80 →
      p.1 ≠ 1977/1750 ∧ p.1 ≠ 3273/1750 := by
  have norm (t : ℝ) (h : t = 3/16 ∨ t = 1/2 ∨ t = 13/16) :
      normalizer t = if t = 1/2 then 1 else 13/16 := by
    rcases h with rfl | rfl | rfl <;>
      norm_num [normalizer,leftWeight,rightWeight,mid_transition,Real.smoothTransition.zero_of_nonpos,
        Real.smoothTransition.one_of_one_le]
  have support (u t : ℝ) (hu : u ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      param 1 1 (u,t) ∈ (cupBand .bottom).support := ⟨_,⟨hu,ht⟩,rfl⟩
  refine ⟨?_,?_,?_,fun p hp hz ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · convert support 1 (3/16) (by norm_num) (by norm_num) using 1
    norm_num [param,scale,radial,dirX,dirZ,norm _ (.inl rfl)]
  · convert support (1/4) (1/2) (by norm_num) (by norm_num) using 1
    norm_num [param,scale,radial,dirX,dirZ,norm _ (.inr (.inl rfl))]
  · convert support 1 (13/16) (by norm_num) (by norm_num) using 1
    norm_num [param,scale,radial,dirX,dirZ,norm _ (.inr (.inr rfl))]
  · exact notMem_section_gap (v := 7/32) (by norm_num) (by linarith only [normalizer_gap.1])
      p (hx.trans (by norm_num [sectionX])) hz hp
  · exact notMem_section_gap (v := 25/32) (by norm_num) (by linarith only [normalizer_gap.2])
      p (hx.trans (by norm_num [sectionX])) hz hp

end Bend

/-- A colored matching takes each full band support onto the corresponding band support. -/
theorem ColoredMatching.image_band_support {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t} {J : AmbientIsotopy}
    (m : ColoredMatching J G H) (i : Fin G.surface.bands) :
    J.endpoint '' (G.surface.band i).support = (H.surface.band (m.bands i)).support := by
  rw [G.surface.band_support_eq_image,H.surface.band_support_eq_image,← m.band_surface,image_image,image_image]
  rfl

namespace QuadraticBend

/-- Each section below the top boundary of the quadratic cup is the union of
at most two connected sets, one parametrized by each half of the bend. -/
theorem cup_section_eq_union {z : ℝ} (hz : z < 1) :
    ∃ L R : Set Space, _root_.IsPreconnected L ∧ _root_.IsPreconnected R ∧
      L ∪ R = {p ∈ (cupBand .bottom).support | p.2.2 = z} := by
  let h := 1-z
  have pos : 0 < h := sub_pos.mpr hz
  let S := {v : ℝ | v ∈ Icc 0 1 ∧ h ≤ (3/5)*depth v ∧ (2/5)*depth v ≤ h}
  have positive {v : ℝ} (hv : v ∈ S) : 0 < depth v := by linarith only [pos,hv.2.1]
  let f (v : ℝ) := point 1 1 (5*(h/depth v-2/5),v)
  have cont : ContinuousOn f S := (smooth_point 1 1).continuous.comp_continuousOn
    ((continuousOn_const.mul ((continuousOn_const.div (by unfold depth; fun_prop)
      (fun _ hm ↦ (positive hm).ne')).sub continuousOn_const)).prodMk continuousOn_id)
  have mono {a b : ℝ} (hab : a ≤ b) (hs : a+b ≤ 1) : depth a ≤ depth b := by
    unfold depth
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs)]
  have anti {a b : ℝ} (hab : a ≤ b) (hs : 1 ≤ a+b) : depth b ≤ depth a := by
    unfold depth
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs)]
  have middle {a v b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hv : v ∈ Icc a b)
      (bounds : depth v ∈ Icc (depth a) (depth b) ∨ depth v ∈ Icc (depth b) (depth a)) : v ∈ S := by
    refine ⟨⟨ha.1.1.trans hv.1,hv.2.trans hb.1.2⟩,?_⟩
    rcases bounds with h | h
    · exact ⟨ha.2.1.trans (by linarith only [h.1]), (by linarith only [h.2,hb.2.2])⟩
    · exact ⟨hb.2.1.trans (by linarith only [h.1]), (by linarith only [h.2,ha.2.2])⟩
  have left : (S ∩ Iic (1/2)).OrdConnected := ⟨by
    intro a ha b hb v hv
    have aa : a ≤ 1/2 := ha.2
    have bb : b ≤ 1/2 := hb.2
    have le := hv.2.trans bb
    exact ⟨middle ha.1 hb.1 hv (.inl ⟨mono hv.1 (by linarith only [aa,le]),
      mono hv.2 (by linarith only [le,bb])⟩),le⟩⟩
  have right : (S ∩ Ici (1/2)).OrdConnected := ⟨by
    intro a ha b hb v hv
    have aa : 1/2 ≤ a := ha.2
    have bb : 1/2 ≤ b := hb.2
    have le := aa.trans hv.1
    exact ⟨middle ha.1 hb.1 hv (.inr ⟨anti hv.2 (by linarith only [le,bb]),
      anti hv.1 (by linarith only [aa,le])⟩),le⟩⟩
  refine ⟨_,_,left.isPreconnected.image f (cont.mono inter_subset_left),
    right.isPreconnected.image f (cont.mono inter_subset_left),?_⟩
  rw [← image_union,← inter_union_distrib_left,Iic_union_Ici,inter_univ]
  ext p
  constructor
  · rintro ⟨v,hv,rfl⟩
    have dp := positive hv
    have rad : h/depth v ∈ Icc (2/5) (3/5) :=
      ⟨(le_div_iff₀ dp).mpr hv.2.2,(div_le_iff₀ dp).mpr hv.2.1⟩
    refine ⟨⟨_,⟨⟨by linarith only [rad.1],by linarith only [rad.2]⟩,hv.1⟩,rfl⟩,?_⟩
    dsimp [f,point,Bend.radial]
    rw [show 2/5+1/5*(5*(h/depth v-2/5)) = h/depth v by ring,one_mul,div_mul_cancel₀ _ dp.ne']
    dsimp [h]
    ring
  · rintro ⟨⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,height⟩
    change 1-1*Bend.radial u*depth v = z at height
    have eq : h = Bend.radial u * depth v := by dsimp [h]; linarith only [height]
    have rad : Bend.radial u ∈ Icc (2/5) (3/5) :=
      ⟨by unfold Bend.radial; linarith only [hu.1],by unfold Bend.radial; linarith only [hu.2]⟩
    have dp : 0 < depth v := by
      by_contra! hn
      linarith only [eq,pos,mul_nonpos_of_nonneg_of_nonpos ((by norm_num : (0:ℝ) ≤ 2/5).trans rad.1) hn]
    refine ⟨v,⟨hv,eq ▸ mul_le_mul_of_nonneg_right rad.2 dp.le,
      eq ▸ mul_le_mul_of_nonneg_right rad.1 dp.le⟩,?_⟩
    dsimp only [f]
    rw [eq,mul_div_cancel_right₀ _ dp.ne',Bend.radial]
    congr 2
    ring

private theorem incompatible_sections (A B : Set ℝ) (hA : A.OrdConnected) (hB : B.OrdConnected)
    (a : 27/26 ∈ A ∪ B) (b : 3/2 ∈ A ∪ B) (c : 51/26 ∈ A ∪ B)
    (gap₁ : (1977/1750 : ℝ) ∉ A ∪ B) (gap₂ : (3273/1750 : ℝ) ∉ A ∪ B) : False := by
  have pairs (S : Set ℝ) (hs : S.OrdConnected) (sub : S ⊆ A ∪ B) :
      (27/26 ∈ S → 3/2 ∈ S → False) ∧ (27/26 ∈ S → 51/26 ∈ S → False) ∧
        (3/2 ∈ S → 51/26 ∈ S → False) :=
    ⟨fun h k ↦ gap₁ (sub (hs.out' h k (by norm_num))), fun h k ↦ gap₁ (sub (hs.out' h k (by norm_num))),
      fun h k ↦ gap₂ (sub (hs.out' h k (by norm_num)))⟩
  have left := pairs A hA subset_union_left
  have right := pairs B hB subset_union_right
  simp only [mem_union] at a b c
  tauto

/-- No continuous map onto the literal cup can reparametrize the height of
the quadratic cup by an injective function fixing the top boundary. -/
theorem not_maps_cup_of_height {F : Space → Space} (cont : ContinuousOn F (cupBand .bottom).support)
    {φ : ℝ → ℝ} (inj : Function.Injective φ) (top : φ 1 = 1)
    (height : ∀ p ∈ (cupBand .bottom).support, (F p).2.2 = φ p.2.2) :
    F '' (cupBand .bottom).support ≠ (Bend.cupBand .bottom).support := by
  intro image
  obtain ⟨a,b,c,gaps⟩ := Bend.cup_section_gaps
  obtain ⟨p,hp,hFp⟩ := (image.symm ▸ b : (3/2,0,71/80) ∈ F '' (cupBand .bottom).support)
  let z := p.2.2
  have targetHeight : φ z = 71/80 := (height p hp).symm.trans (congrArg (fun x : Space ↦ x.2.2) hFp)
  have slabP := (height_bounds .bottom hp).2
  have hz : z < 1 := lt_of_le_of_ne slabP (by intro e; rw [e,top] at targetHeight; norm_num at targetHeight)
  obtain ⟨L,R,hL,hR,eq⟩ := cup_section_eq_union hz
  let x (p : Space) := (F p).1
  have sub : L ∪ R ⊆ (cupBand .bottom).support := fun p h ↦ (eq ▸ h : p ∈ {q ∈ (cupBand .bottom).support | q.2.2 = z}).1
  have connected (S : Set Space) (hS : _root_.IsPreconnected S) (inc : S ⊆ L ∪ R) :
      (x '' S).OrdConnected := (hS.image x ((cont.mono (inc.trans sub)).fst)).ordConnected
  have occurs (q : Space) (hq : q ∈ (Bend.cupBand .bottom).support) (he : q.2.2 = 71/80) :
      q.1 ∈ x '' L ∪ x '' R := by
    obtain ⟨r,hr,rfl⟩ := (image.symm ▸ hq : q ∈ F '' (cupBand .bottom).support)
    rw [← image_union,eq]
    exact ⟨r,⟨hr,inj (((height r hr).symm.trans he).trans targetHeight.symm)⟩,rfl⟩
  have absent (u : ℝ) (gap : u = 1977/1750 ∨ u = 3273/1750) : u ∉ x '' L ∪ x '' R := by
    rw [← image_union,eq]
    rintro ⟨q,⟨hq,hzq⟩,rfl⟩
    have missed := gaps (F q) (image ▸ mem_image_of_mem F hq) ((height q hq).trans (hzq ▸ targetHeight))
    exact gap.elim missed.1 missed.2
  exact incompatible_sections _ _ (connected L hL subset_union_left) (connected R hR subset_union_right)
    (occurs _ a rfl) (occurs _ b rfl) (occurs _ c rfl) (absent _ (.inl rfl)) (absent _ (.inr rfl))

/-- Even an arbitrary change of height followed by a level-preserving
horizontal isotopy cannot identify this complete single-event cup with the
literal cup generator. -/
theorem isEmpty_matching_cup_of_height {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (V : C) (J : AmbientIsotopy) {φ : ℝ → ℝ} (inj : Function.Injective φ) (top : φ 1 = 1)
    (height : ∀ p ∈ slab, (J.endpoint p).2.2 = φ p.2.2) :
    IsEmpty (ColoredMatching J (coloredCup V).val (Bend.coloredCup V .bottom).val) := by
  refine ⟨fun m ↦ not_maps_cup_of_height J.differentiable_endpoint.continuous.continuousOn inj top
    (fun p hp ↦ height p ((coloredCup V).val.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨(0 : Fin 1),hp⟩))))) ?_⟩
  exact m.image_band_support (0 : Fin 1)

private theorem unshift_band {P Q : Band} {s : ℝ → ℝ}
    (eq : ∀ q ∈ unitSquare, Q.param q = lateralShift s (P.param q)) :
    lateralShift (-s) '' Q.support = P.support := by
  rw [SmoothPatch.support,image_image]
  apply image_congr
  intro q hq
  rw [eq q hq,lateralShift_leftInverse]

/-- Placing empty vertical contexts on both sides of the literal cup also
preserves the obstruction. At each height those placements are translations. -/
theorem isEmpty_matching_cup_contexts_of_height {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (V : C)
    {L K : ColoredRibbonSurface C [] [.down V,.up V]}
    (left : IsJuxtaposition (verticalTangle []).val (Bend.coloredCup V .bottom).val L)
    (right : IsJuxtaposition L (verticalTangle []).val K)
    (J : AmbientIsotopy) {φ : ℝ → ℝ} (inj : Function.Injective φ) (top : φ 1 = 1)
    (height : ∀ p ∈ slab, (J.endpoint p).2.2 = φ p.2.2) :
    IsEmpty (ColoredMatching J (coloredCup V).val K) := by
  obtain ⟨l⟩ := left
  obtain ⟨k⟩ := right
  refine ⟨fun m ↦ ?_⟩
  let j := l.bands (.inr (0 : Fin 1))
  let b := k.bands (.inl j)
  let i := m.bands.symm b
  let f := lateralShift (-l.placement.rightShift)
  let g := lateralShift (-k.placement.leftShift)
  have cf := (contDiff_lateralShift l.placement.right_smooth.neg).continuous
  have cg := (contDiff_lateralShift k.placement.left_smooth.neg).continuous
  apply not_maps_cup_of_height (F := f ∘ g ∘ J.endpoint)
    ((cf.comp (cg.comp J.differentiable_endpoint.continuous)).continuousOn) inj top
    (fun p hp ↦ height p ((coloredCup V).val.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩)))))
  have band : J.endpoint '' (cupBand .bottom).support = (K.surface.band b).support := by
    have he := m.image_band_support i
    rw [show m.bands i = b from m.bands.apply_symm_apply b] at he
    exact he
  rw [Set.image_comp,Set.image_comp,band]
  have rightEq : g '' (K.surface.band b).support = (L.surface.band j).support :=
    unshift_band (k.left.band j)
  have leftEq : f '' (L.surface.band j).support = (Bend.cupBand .bottom).support :=
    unshift_band (l.right.band (0 : Fin 1))
  rw [rightEq,leftEq]

end QuadraticBend

end

end Turaev94.RibbonGraphs
