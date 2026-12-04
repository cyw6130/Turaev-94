/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.RescaledBand
public import Turaev94.RibbonGraphs.Elementary
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Through bands restricted to a collared horizontal strip

The two cut faces can have different orders of the bands. At either face the
slot permutation records the full parametrized boundary interval. Pullback
of a defining function and transport of the transverse field give the seam
and orientation conditions in the rescaled slab.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.HeightStrip

open Set Filter
open scoped Topology ContDiff

noncomputable section

/-- Band charts at a product cut agree with vertical rectangles across the entire width.
The one-sided neighborhood allows either cut to be a boundary of the original slab. -/
def HasBandCollar (G : RibbonSurface k l) (c : ℝ) (slot : Fin G.bands ≃ Fin n) : Prop :=
  ∀ᶠ z in 𝓝[Icc 0 1] c, ∀ i u, u ∈ Icc 0 1 →
    (G.band i).param (u,z) = rectangleParam (slot i) (u,z)

variable (S : HeightStrip) {k l : ℕ} (G : RibbonSurface k l)
  (height_eq : ∀ i p, p ∈ unitSquare → ((G.band i).param p).2.2 = p.2)

/-- Rescaled band pieces, indexed by their original band numbers. -/
def pieces : RibbonPieces where
  bands := G.bands
  coupons := 0
  annuli := 0
  band i := S.band (G.band i)
  coupon := Fin.elim0
  annulus := Fin.elim0

private theorem mem_pieces (p : Space) : p ∈ (S.pieces G).support ↔
    ∃ i, p ∈ (S.band (G.band i)).support := by
  simp only [pieces,RibbonPieces.support,mem_union,mem_iUnion,IsEmpty.exists_iff,or_false]

include height_eq in
private theorem embed_mem_support {p} (hp : p ∈ (S.pieces G).support) : S.embed p ∈ G.support := by
  obtain ⟨i,hi⟩ := (S.mem_pieces G p).mp hp
  exact .inl (.inl (mem_iUnion.mpr ⟨i,((S.mem_band_support _ (height_eq i) p).mp hi).1⟩))

variable {n m : ℕ} (slot : (e : Base) → Fin G.bands ≃ Fin (e.casesOn n m))
  (collar : ∀ e, HasBandCollar G (S.height e.coordinate) (slot e))

/-- The two boundary permutations give the ports of a through strip. -/
def ends {N n m : ℕ} (perm : (e : Base) → Fin N ≃ Fin (e.casesOn n m)) :
    Fin N × Base ≃ Port n m 0 (fun q ↦ q.elim0) where
  toFun
  | (i,.bottom) => .input (perm .bottom i)
  | (i,.top) => .output (perm .top i)
  invFun
  | .input j => ((perm .bottom).symm j,.bottom)
  | .output j => ((perm .top).symm j,.top)
  | .coupon q _ _ => q.elim0
  left_inv := by rintro ⟨i, _|_⟩ <;> simp
  right_inv := by rintro (i|j|q) <;> first | exact q.elim0 | simp

include collar in
private theorem collar_rescaled (e : Base) :
    ∀ᶠ z in 𝓝[Icc 0 1] e.coordinate, ∀ i u, u ∈ Icc 0 1 →
      (S.band (G.band i)).param (u,z) = rectangleParam (slot e i) (u,z) := by
  have hc : Continuous S.height := continuous_const.add (continuous_const.mul continuous_id)
  have ht := hc.continuousWithinAt.tendsto_nhdsWithin (x := e.coordinate) (s := Icc (0:ℝ) 1)
    (t := Icc (0:ℝ) 1) (fun _ hz ↦ S.height_mem_unit hz)
  filter_upwards [ht.eventually (collar e)] with z hz
  intro i u hu
  change S.normalize ((G.band i).param (u,S.height z)) = _
  rw [hz i u hu,rectangleParam_apply,rectangleParam_apply]
  exact Prod.ext rfl (Prod.ext rfl (S.unitHeight_height z))

private theorem coordinate_mem (e : Base) : e.coordinate ∈ Icc (0:ℝ) 1 := by
  cases e <;> norm_num [Base.coordinate]

include height_eq in
private theorem rescaled_height (i) {p} (hp : p ∈ unitSquare) :
    ((S.band (G.band i)).param p).2.2 = p.2 := by
  change S.unitHeight ((G.band i).param (p.1,S.height p.2)).2.2 = _
  rw [height_eq i (p.1,S.height p.2) ⟨hp.1,S.height_mem_unit hp.2⟩,S.unitHeight_height]

include collar in
private theorem base_at (e : Base) (i : Fin G.bands) :
    (S.band (G.band i)).base e = standardInterval (slot e i) e.coordinate := by
  rw [← verticalBand_base (slot e i) .bottom e]
  exact image_congr ((mem_of_mem_nhdsWithin (coordinate_mem e) (S.collar_rescaled G slot collar e)) i)

include collar in
private theorem boundary_deriv (e : Base) (i : Fin G.bands) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (eq : q.2 = e.coordinate) :
    fderiv ℝ (S.band (G.band i)).param q = verticalLinear := by
  have h : Tendsto Prod.snd (𝓝[unitSquare] q) (𝓝[Icc 0 1] e.coordinate) := by
    rw [← eq]
    exact continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hp ↦ hp.2)
  have agree : (S.band (G.band i)).param =ᶠ[𝓝[unitSquare] q] rectangleParam (slot e i) := by
    filter_upwards [h.eventually (S.collar_rescaled G slot collar e),self_mem_nhdsWithin]
      with p atHeight hp
    exact atHeight i p.1 hp.1
  have hd := agree.fderivWithin_eq_of_mem (𝕜 := ℝ) hq
  have uniq : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hu := uniq q hq
  rw [fderivWithin_eq_fderiv hu ((S.band (G.band i)).smooth.differentiable (by decide) q),
    fderivWithin_eq_fderiv hu (show DifferentiableAt ℝ (rectangleParam (slot e i)) q from
      (verticalBand (slot e i) .bottom).smooth.differentiable (by decide) q),
    rectangleParam_fderiv] at hd
  exact hd

include height_eq in
private theorem slice_support {z : ℝ} (hz : z ∈ Icc 0 1) {N : ℕ} (perm : Fin G.bands ≃ Fin N)
    (prod : ∀ i u, u ∈ Icc (0:ℝ) 1 →
      (S.band (G.band i)).param (u,z) = rectangleParam (perm i) (u,z))
    (p : Space) (hp : p.2.2 = z) :
    p ∈ (S.pieces G).support ↔ ∃ j : Fin N, p ∈ standardInterval j p.2.2 := by
  rw [S.mem_pieces,perm.surjective.exists (p := fun j ↦ p ∈ standardInterval j p.2.2)]
  apply exists_congr
  intro i
  have vert := (mem_verticalBand_iff (perm i) .bottom p).trans (and_iff_left (hp ▸ hz))
  rw [← vert]
  constructor
  · rintro ⟨⟨u,v⟩,huv,he⟩
    have hv : v = z := (S.rescaled_height G height_eq i huv).symm.trans
      ((congrArg (fun q : Space ↦ q.2.2) he).trans hp)
    subst v
    exact ⟨_,huv,(prod i u huv.1).symm.trans he⟩
  · rintro ⟨⟨u,v⟩,huv,he⟩
    change rectangleParam (perm i) (u,v) = p at he
    rw [rectangleParam_apply] at he
    have hv : v = z := (congrArg (fun q : Space ↦ q.2.2) he).trans hp
    subst v
    exact ⟨_,huv,(prod i u huv.1).trans ((rectangleParam_apply ..).trans he)⟩

/-- The ribbon surface of all through bands of the displayed strip at unit height. -/
def surface : RibbonSurface n m where
  toRibbonPieces := S.pieces G
  arity q := q.elim0
  ends := ends slot
  interval q := q.elim0
  ordered q := q.elim0
  base_eq i e := by cases e <;> exact S.base_at G slot collar _ i
  disjoint_bands := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hi hj
    exact disjoint_left.mp (G.disjoint_bands hij)
      ((S.mem_band_support _ (height_eq i) p).mp hi).1
      ((S.mem_band_support _ (height_eq j) p).mp hj).1
  disjoint_annuli q := q.elim0
  disjoint_coupons q := q.elim0
  band_annulus _ q := q.elim0
  coupon_annulus q := q.elim0
  band_coupon _ q := q.elim0
  in_slab p hp := by
    obtain ⟨i,hi⟩ := (S.mem_pieces G p).mp hp
    exact ((S.mem_band_support _ (height_eq i) p).mp hi).2
  smooth_seams p hp := by
    obtain ⟨U,f,ho,hm,hf,hd,h⟩ := G.smooth_seams (S.embed p) (S.embed_mem_support G height_eq hp)
    refine ⟨S.embed ⁻¹' U,f ∘ S.embed,ho.preimage S.smooth_embed.continuous,hm,
      hf.comp S.smooth_embed,?_,fun q hq ↦ h _ ⟨hq.1,S.embed_mem_support G height_eq hq.2⟩⟩
    rw [fderiv_comp _ (hf.differentiable (by decide) _) (S.smooth_embed.differentiable (by decide) _),
      (S.hasFDerivAt_embed _).fderiv]
    intro zero
    apply hd
    apply DFunLike.ext
    intro v
    obtain ⟨w,rfl⟩ := scaleLinear_surjective (sub_ne_zero.mpr S.lt.ne') v
    exact DFunLike.congr_fun zero w
  orientation := by
    obtain ⟨v,hv,hpos,_⟩ := G.orientation
    let field (q : Space) := scaleLinear (S.upper-S.lower)⁻¹ (v (S.embed q))
    have pos (i) : (S.band (G.band i)).positivelyOriented field := by
      intro p hp
      have pt := S.embed_normalize ((G.band i).param (p.1,S.height p.2))
      change 0 < orientedVolume _ _ (scaleLinear _ (v (S.embed (S.normalize _))))
      rw [pt,S.orientedVolume_band]
      exact hpos i _ ⟨hp.1,S.height_mem_unit hp.2⟩
    refine ⟨field,(scaleLinear _).continuous.continuousOn.comp
      (hv.comp S.smooth_embed.continuous.continuousOn (fun _ ↦ S.embed_mem_support G height_eq))
      (mapsTo_univ _ _),pos,fun q ↦ q.elim0,fun q ↦ q.elim0,?_⟩
    intro p hp hf
    obtain ⟨i,q,hq,rfl⟩ := (S.mem_pieces G p).mp hp
    have z := S.rescaled_height G height_eq i hq
    obtain ⟨e,he⟩ : ∃ e : Base, q.2 = e.coordinate :=
      hf.elim (fun h ↦ ⟨.bottom,z.symm.trans h⟩) (fun h ↦ ⟨.top,z.symm.trans h⟩)
    have pp := pos i q hq
    rw [S.boundary_deriv G slot collar e i hq he] at pp
    norm_num [verticalLinear,orientedVolume] at pp ⊢
    linarith
  collars := by
    have bot := S.collar_rescaled G slot collar .bottom
    have top := S.collar_rescaled G slot collar .top
    obtain ⟨r,hr,lo⟩ := Metric.mem_nhdsWithin_iff.mp bot
    obtain ⟨s,hs,hi⟩ := Metric.mem_nhdsWithin_iff.mp top
    let δ := min (min r s) (1/2) / 2
    have hδ : 0 < δ := half_pos (lt_min (lt_min hr hs) (by norm_num))
    have dr := min_le_left (min r s) (1/2:ℝ)
    have dh := min_le_right (min r s) (1/2:ℝ)
    have rδ : δ < r := by dsimp [δ]; linarith [min_le_left r s]
    have sδ : δ < s := by dsimp [δ]; linarith [min_le_right r s]
    have small : δ < 1/2 := by dsimp [δ]; linarith
    refine ⟨δ,hδ,small,fun p hp ↦ ?_,fun p hp ↦ ?_⟩
    · have hz : p.2.2 ∈ Icc (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
      apply S.slice_support G height_eq hz (slot .bottom) _ p rfl
      apply lo
      exact ⟨by simpa only [Metric.mem_ball,Base.coordinate,Real.dist_eq,sub_zero,
        abs_of_nonneg hp.1] using hp.2.trans_lt rδ,hz⟩
    · have hz : p.2.2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
      apply S.slice_support G height_eq hz (slot .top) _ p rfl
      apply hi
      exact ⟨by rw [Metric.mem_ball,Base.coordinate,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp.2)]
                linarith [hp.1],hz⟩

open CategoryTheory

/-- Signed color of a band whose chart height increases from the lower face to the upper face. -/
def throughColor {C : Type*} (B : Band) (V : C) : SignedColor C :=
  if B.start = .top then .down V else .up V

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} (color : Fin G.bands → C)

/-- Color the rescaled strip using the same band colors and the order on each cut. -/
def coloredTangle
    (slot : (e : Base) → Fin G.bands ≃ Fin (e.casesOn s.length t.length))
    (collar : ∀ e, HasBandCollar G (S.height e.coordinate) (slot e))
    (bottom : ∀ i, throughColor (G.band i) (color i) = s.get (slot .bottom i))
    (top : ∀ i, throughColor (G.band i) (color i) = t.get (slot .top i)) :
    ColoredRibbonTangle C s t :=
  ⟨{ surface := S.surface G height_eq slot collar
     bandColor := color
     annulusColor := Fin.elim0
     couponColor := fun q ↦ q.elim0
     input_colors := fun j ↦ by
       let i := (slot .bottom).symm j
       have he := bottom i
       dsimp only [i] at he
       rw [Equiv.apply_symm_apply] at he
       change throughColor (G.band i) (color i) = s.get j at he
       change (if !(decide ((G.band i).start = .bottom)) then SignedColor.down (color i) else SignedColor.up (color i)) = _
       cases h : (G.band i).start <;> simpa [throughColor,h] using he
     output_colors := fun j ↦ by
       let i := (slot .top).symm j
       have he := top i
       dsimp only [i] at he
       rw [Equiv.apply_symm_apply] at he
       change throughColor (G.band i) (color i) = t.get j at he
       change (if decide ((G.band i).start = .top) then SignedColor.down (color i) else SignedColor.up (color i)) = _
       cases h : (G.band i).start <;> simpa [throughColor,h] using he }, rfl⟩

end

end Turaev94.RibbonGraphs.HeightStrip
