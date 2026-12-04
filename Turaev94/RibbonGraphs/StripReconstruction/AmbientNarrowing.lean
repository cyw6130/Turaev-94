/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.NarrowedSurface
import Turaev94.RibbonGraphs.StripReconstruction.PatchExtension
import Turaev94.RibbonGraphs.StripReconstruction.PatchIsotopy
import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSurface
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Relative ambient isotopy of a width contraction

Fractional powers of the positive width ratios give compatible small steps.
The supported steps act on all strands at once and fix every coupon.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.WidthContraction

open Set Filter Function CategoryTheory LateralPlacement
open scoped Topology ContDiff

variable {k l : ℕ} (G : RibbonSurface k l)

/-- The smooth chart of a core-carrying piece. -/
private def originalPatch : G.Strand → SmoothPatch
  | .inl b => (G.band b).toSmoothPatch
  | .inr a => (G.annulus a).toSmoothPatch

private theorem originalPatch_disjoint : Pairwise fun i j ↦
    Disjoint (originalPatch G i).support (originalPatch G j).support := by
  rintro (b|a) (c|d) ne
  · exact G.disjoint_bands (fun h ↦ ne (congrArg Sum.inl h))
  · exact G.band_annulus b d
  · exact (G.band_annulus c a).symm
  · exact G.disjoint_annuli (fun h ↦ ne (congrArg Sum.inr h))

private theorem active_band_avoids {b : Fin G.bands} {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    (ne : ∀ e : Base, p.2 ≠ e.coordinate) :
    ((G.band b).param p).2.2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ q, (G.band b).param p ∉ (G.coupon q).support := by
  let x := (G.band b).param p
  have mem : x ∈ (G.band b).support := ⟨p,hp,rfl⟩
  have out (e : Base) : x ∉ (G.band b).base e := by
    rintro ⟨u,hu,he⟩
    have hu' : (u,e.coordinate) ∈ unitSquare := ⟨hu,by cases e <;> norm_num [Base.coordinate]⟩
    exact ne e (congrArg Prod.snd ((G.band b).embedding hu' hp he)).symm
  have hs : x ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b,mem⟩))
  have hz : ¬(x.2.2 = 0 ∨ x.2.2 = 1) := by
    intro h
    obtain ⟨c,e,hc,_⟩ := G.exists_free_base hs h
    by_cases eq : c = b
    · exact out e (eq ▸ hc)
    · exact disjoint_left.mp (G.disjoint_bands eq) ((G.band c).base_subset_support e hc) mem
  refine ⟨⟨(G.in_slab x hs).1.lt_of_ne (fun h ↦ hz (.inl h.symm)),
    (G.in_slab x hs).2.lt_of_ne (fun h ↦ hz (.inr h))⟩,?_⟩
  intro q hq
  obtain ⟨e,_,_,_,he⟩ := (G.band_coupon b q x).mp ⟨mem,hq⟩
  exact out e he

/-- Simultaneous compact plateaus for all width changes, equal to one on
the active chart parameters and disjoint from the other pieces. -/
private theorem exists_width_plateaus (r : Fin G.bands → ℝ → ℝ)
    (ends : ∀ b (e : Base), r b =ᶠ[𝓝 e.coordinate] fun _ ↦ 1) :
    ∃ β : G.Strand → Space → ℝ, (∀ i, ContDiff ℝ ∞ (β i)) ∧
      (∀ i, HasCompactSupport (β i)) ∧ (∀ i x, x ∈ tsupport (β i) →
        x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ q, x ∉ (G.coupon q).support) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport (β i)) (originalPatch G j).support) ∧
      (∀ b p, p ∈ unitSquare → r b p.2 ≠ 1 → β (.inl b) ((G.band b).param p) = 1) ∧
      ∀ j p, p ∈ unitSquare → β (.inr j) ((G.annulus j).param p) = 1 := by
  classical
  let E b := closure {t | r b t ≠ 1}
  let active : G.Strand → Set Space := fun i ↦ match i with
    | .inl b => (G.band b).param '' (unitSquare ∩ Prod.snd ⁻¹' E b)
    | .inr j => (G.annulus j).support
  have compact (i) : IsCompact (active i) := by
    cases i with
    | inl b => exact ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_closure.preimage continuous_snd)).image (G.band b).smooth.continuous
    | inr j => exact (G.annulus j).isCompact_support
  let U (i : G.Strand) : Set Space := ((fun x : Space ↦ x.2.2) ⁻¹' Ioo 0 1) ∩
    (⋂ q, (G.coupon q).supportᶜ) ∩ ⋂ j : {j : G.Strand // j ≠ i}, (originalPatch G j.val).supportᶜ
  have op i : IsOpen (U i) := ((isOpen_Ioo.preimage continuous_snd.snd).inter
    (isOpen_iInter_of_finite fun q ↦ (G.coupon q).isCompact_support.isClosed.isOpen_compl)).inter
      (isOpen_iInter_of_finite fun j ↦ (originalPatch G j.val).isCompact_support.isClosed.isOpen_compl)
  have sub (i) : active i ⊆ U i := by
    intro x hx
    have onP : x ∈ (originalPatch G i).support := by
      cases i with
      | inl b => obtain ⟨p,hp,rfl⟩ := hx; exact ⟨p,hp.1,rfl⟩
      | inr j => exact hx
    refine ⟨?_,mem_iInter.mpr fun j hj ↦ disjoint_left.mp (originalPatch_disjoint G j.property) hj onP⟩
    suffices H : x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ q, x ∉ (G.coupon q).support from
      ⟨H.1,mem_iInter.mpr H.2⟩
    cases i with
    | inl b =>
      obtain ⟨p,⟨hp,he⟩,rfl⟩ := hx
      apply active_band_avoids G hp
      intro e eq
      apply (mem_closure_iff_frequently.mp he)
      exact eq.symm ▸ (ends b e).mono (fun t ht hh ↦ hh ht)
    | inr j => exact ⟨G.annulus_interior j hx,fun q hq ↦ disjoint_left.mp (G.coupon_annulus q j) hq hx⟩
  choose β sm cp inc one using fun i ↦ exists_smooth_plateau (compact i) (op i) (sub i)
  exact ⟨β,sm,cp,fun i x hx ↦ ⟨(inc i hx).1.1,mem_iInter.mp (inc i hx).1.2⟩,
    fun i j ne ↦ disjoint_left.mpr fun x hx ↦ mem_iInter.mp (inc i hx).2 ⟨j,ne.symm⟩,
    fun b p hp hn ↦ (one (.inl b) _ ⟨p,⟨hp,subset_closure hn⟩,rfl⟩).self_of_nhds,
    fun j p hp ↦ (one (.inr j) _ ⟨p,hp,rfl⟩).self_of_nhds⟩

private noncomputable def widthPower (a r : ℝ) := Real.exp (a * Real.log r)

private theorem widthPower_mem {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Ioc (0 : ℝ) 1) :
    widthPower a r ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos hr.1.le hr.2))⟩

private noncomputable def coreWidth (r u : ℝ) := 1/2 + r*(u-1/2)

private noncomputable def annulusWidthMap (r : ℝ) (p : ℝ × ℝ) := (p.1,coreWidth r p.2)

private theorem coreWidth_add (a b r u : ℝ) : coreWidth (widthPower a r) (coreWidth (widthPower b r) u) =
    coreWidth (widthPower (a+b) r) u := by
  simp only [coreWidth,widthPower,add_mul,Real.exp_add]
  ring

/-- Thin every band and annulus simultaneously by prescribed smooth positive
ratios. Chart equality holds on the full squares including the annular seam.
The isotopy endpoint fixes a neighborhood of every coupon point. -/
private theorem exists_ambient_width_contraction {k l : ℕ} (G : RibbonSurface k l)
    (r : Fin G.bands → ℝ → ℝ) (ρ : Fin G.annuli → ℝ) (sm : ∀ i, ContDiff ℝ ∞ (r i))
    (bound : ∀ b t, r b t ∈ Ioc (0 : ℝ) 1) (radial : ∀ j, ρ j ∈ Ioc (0 : ℝ) 1)
    (ends : ∀ b (e : Base), r b =ᶠ[𝓝 e.coordinate] fun _ ↦ 1) :
    ∃ I : AmbientIsotopy, (∀ q x, x ∈ (G.coupon q).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      (∀ b, EqOn (I.endpoint ∘ (G.band b).param) ((G.band b).param ∘ affineWidth (r b)) unitSquare) ∧
      ∀ j, EqOn (I.endpoint ∘ (G.annulus j).param) ((G.annulus j).param ∘ annulusWidthMap (ρ j)) unitSquare := by
  classical
  obtain ⟨β,cs,cp,sub,apart,one,ringOne⟩ := exists_width_plateaus G r ends
  let φ : G.Strand → ℝ → (ℝ × ℝ) → ℝ × ℝ
    | .inl b,a => affineWidth (fun t ↦ widthPower a (r b t))
    | .inr j,a => annulusWidthMap (widthPower a (ρ j))
  have regular (i) : ContDiff ℝ ∞ (uncurry (φ i)) := by
    cases i with
    | inl b =>
      have logR := (sm b).log (fun t ↦ (bound b t).1.ne')
      exact (contDiff_const.add ((Real.contDiff_exp.comp (contDiff_fst.mul
        (logR.comp contDiff_snd.snd))).mul (contDiff_snd.fst.sub contDiff_const))).prodMk contDiff_snd.snd
    | inr j =>
      exact contDiff_snd.fst.prodMk (contDiff_const.add ((Real.contDiff_exp.comp
        (contDiff_fst.mul contDiff_const)).mul (contDiff_snd.snd.sub contDiff_const)))
  have pres (i a) (ha : 0 ≤ a) : MapsTo (φ i a) unitSquare unitSquare := by
    cases i with
    | inl b => exact fun p hp ↦ ⟨width_mem (widthPower_mem ha (bound b _)) hp.1,hp.2⟩
    | inr j => exact fun p hp ↦ ⟨hp.1,width_mem (widthPower_mem ha (radial j)) hp.2⟩
  have start (i p) : φ i 0 p = p := by
    cases i <;> simp [φ,affineWidth,annulusWidthMap,coreWidth,widthPower]
  have add (i a b p) : φ i a (φ i b p) = φ i (a+b) p := by
    cases i <;> exact Prod.ext (by first | rfl | apply coreWidth_add) (by first | rfl | apply coreWidth_add)
  let h (i : G.Strand) (a : ℝ) (p : ℝ × ℝ) := (originalPatch G i).param (φ i a p) - (originalPatch G i).param p
  have hs i : ContDiff ℝ ∞ (uncurry (h i)) :=
    ((originalPatch G i).smooth.comp (regular i)).sub ((originalPatch G i).smooth.comp contDiff_snd)
  have extend (i) : ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare, g a ((originalPatch G i).param p) = h i a p := by
    cases i with
    | inl b => exact exists_rectangle_extension (G.band b).toRectangle _ (hs _)
    | inr j =>
      apply exists_annulus_extension (G.annulus j) _ (hs _)
      intro a ha u hu x
      exact congrArg₂ (· - ·) (by exact (G.annulus j).periodic _ (width_mem (widthPower_mem ha.1 (radial j)) hu) x)
        (by exact (G.annulus j).periodic _ hu x)
  choose g smooth agree using extend
  let v (i : G.Strand) (a : ℝ) (x : Space) := β i x • g i a x
  have own i a (ha : a ∈ Icc (0 : ℝ) 1) p (hp : p ∈ unitSquare) :
      v i a ((originalPatch G i).param p) = (originalPatch G i).param (φ i a p) - (originalPatch G i).param p := by
    dsimp only [v]
    rw [agree _ _ ha _ hp]
    cases i with
    | inl b =>
      by_cases eq : r b p.2 = 1
      · have fixed : φ (.inl b) a p = p := by simp [φ,affineWidth,widthPower,eq]
        simp [h,fixed]
      · exact (one _ _ hp eq) ▸ one_smul ℝ _
    | inr j => exact (ringOne _ _ hp) ▸ one_smul ℝ _
  obtain ⟨I,fix,onP⟩ := exists_isotopy_of_patch_semigroups (originalPatch G) φ pres start add v
    (fun i ↦ ((cs i).comp contDiff_snd).smul (smooth i)) _ cp (fun i x hx ↦ (sub i x hx).1)
    (fun i a x hx ↦ by simp [v,image_eq_zero_of_notMem_tsupport hx]) apart own
  let K := ⋃ i, tsupport (β i)
  have hk : IsCompact K := isCompact_iUnion cp
  have off (x : Space) (hx : x ∉ K) := fix x (fun i hi ↦ hx (mem_iUnion.mpr ⟨i,hi⟩))
  refine ⟨I,?_,?_,?_⟩
  · intro q x hx
    have avoid : x ∉ K := fun hx' ↦ (mem_iUnion.mp hx').elim fun i hi ↦ (sub i x hi).2 q hx
    exact mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds avoid) fun y hy ↦ off y hy
  · intro b p hp
    simpa [φ,affineWidth,widthPower,Real.exp_log (bound b p.2).1,originalPatch] using onP (.inl b) p hp
  · intro j p hp
    simpa [φ,annulusWidthMap,widthPower,Real.exp_log (radial j).1,originalPatch] using onP (.inr j) p hp


/-- The colored narrowed graph at any time represents the original relative isotopy class. -/
theorem ambientIsotopic_graph (W : WidthContraction) (τ : ℝ)
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t) :
    AmbientIsotopic G (W.graph τ G) := by
  let r (v : ℝ) := W.factor τ (profile W.endMargin v)
  have smooth : ContDiff ℝ ∞ r := by unfold r factor profile; fun_prop
  have ends (e : Base) : r =ᶠ[𝓝 e.coordinate] fun _ ↦ 1 := by
    cases e with
    | bottom =>
      filter_upwards [gt_mem_nhds (show (0:ℝ) < W.endMargin/2 from half_pos W.endMargin_pos)]
        with v hv
      simp only [r,profile_lower W.endMargin_pos hv.le,factor,mul_zero,zero_mul,sub_zero]
    | top =>
      filter_upwards [lt_mem_nhds (show 1-W.endMargin/2 < 1 from sub_lt_self _ (half_pos W.endMargin_pos))]
        with v hv
      simp only [r,profile_upper W.endMargin_pos hv.le,factor,mul_zero,zero_mul,sub_zero]
  obtain ⟨I,fix,band,ann⟩ := exists_ambient_width_contraction G.surface
    (fun _ ↦ r) (fun _ ↦ W.factor τ 1) (fun _ ↦ smooth)
    (fun _ v ↦ W.factor_mem τ (W.profile_mem v))
    (fun _ ↦ W.factor_mem τ (right_mem_Icc.mpr zero_le_one)) (fun _ ↦ ends)
  have coupon (q : Fin G.surface.coupons) : EqOn (I.endpoint ∘ (G.surface.coupon q).param)
      (G.surface.coupon q).param unitSquare := fun p hp ↦ (fix q _ ⟨p,hp,rfl⟩).self_of_nhds
  refine ⟨I,⟨{
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_surface := fun i ↦ I.image_orientedSupport
      (fun x hx ↦ G.surface.in_slab x (.inl (.inl (mem_iUnion.mpr ⟨i,hx⟩)))) (band i)
    band_bases := fun i ↦ ⟨Equiv.refl _,rfl,SmoothPatch.image_base_of_endpoint (band i)⟩
    band_color := fun _ ↦ rfl
    annulus_surface := fun i ↦ I.image_orientedSupport
      (fun x hx ↦ G.surface.in_slab x (.inl (.inr (mem_iUnion.mpr ⟨i,hx⟩)))) (ann i)
    annulus_direction := fun i ↦ SmoothPatch.image_base_of_endpoint (ann i) _
    annulus_color := fun _ ↦ rfl
    coupon_surface := fun i ↦ I.image_orientedSupport
      (fun x hx ↦ G.surface.in_slab x (.inr (mem_iUnion.mpr ⟨i,hx⟩))) (coupon i)
    coupon_bases := fun i ↦ SmoothPatch.image_base_of_endpoint (coupon i)
    coupon_attachments := ?_
    coupon_boundary := fun _ e ↦ by cases e <;> rfl
    coupon_color := fun _ ↦ HEq.rfl }⟩⟩
  intro q e
  simp only [RibbonSurface.attachmentImages,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [image_image]
  apply image_congr
  intro u hu
  apply coupon q
  exact ⟨⟨(G.surface.interval q e i).left_pos.le.trans hu.1,
    hu.2.trans (G.surface.interval q e i).right_lt_one.le⟩,by cases e <;> norm_num [Base.coordinate]⟩

end Turaev94.RibbonGraphs.WidthContraction
