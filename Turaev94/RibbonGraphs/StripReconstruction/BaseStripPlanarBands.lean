/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.BaseStripNarrowing
public import Turaev94.RibbonGraphs.StripReconstruction.NarrowedSlicing
public import Turaev94.RibbonGraphs.Soundness.SlicedLift
import Turaev94.RibbonGraphs.StripReconstruction.PatchExtension
import Turaev94.RibbonGraphs.StripReconstruction.AmbientNarrowing
import Turaev94.RibbonGraphs.CategoryProofs.ChainInverse
import Turaev94.RibbonGraphs.StripReconstruction.ExtremumCores
import Turaev94.RibbonGraphs.StripReconstruction.RegularBandCores

/-!
# Planar representatives of crossing-free base strips

For a coupon-free strip the two bases of each band lie on the boundary
planes. If the core projection is injective, projection embeds the union of
the cores and bases. A common width contraction gives disjoint embedded
pictures of the full bands, on which a single depth translation is prescribed.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function CategoryTheory StandardProjection LateralPlacement
open scoped ContDiff Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem depth_zero_at_end (A : RibbonSurface k l) {x : Space} (hx : x ∈ A.support)
    (endpt : x.2.2 = 0 ∨ x.2.2 = 1) : x.2.1 = 0 := by
  rcases endpt with lo | hi
  · obtain ⟨i,mem⟩ := (A.mem_bottom_iff x.1 x.2.1).mp
      (show (x.1,x.2.1,0) ∈ A.support from lo ▸ hx)
    exact mem.2.1
  · obtain ⟨i,mem⟩ := (A.mem_top_iff x.1 x.2.1).mp
      (show (x.1,x.2.1,1) ∈ A.support from hi ▸ hx)
    exact mem.2.1

private theorem picture_injOn_band_core_and_bases (noc : G.surface.coupons = 0)
    (injective : Injective G.surface.location) :
    InjOn picture (⋃ i, (G.surface.band i).param '' bandCoreAndBases) := by
  let A := G.surface
  let : IsEmpty (Fin A.coupons) := noc ▸ Fin.isEmpty
  have classify (i : Fin A.bands) {p : ℝ × ℝ} (hp : p ∈ bandCoreAndBases) :
      (∃ r : A.CorePoint, A.coreCurve r.1 r.2 = (A.band i).param p) ∨
      ((A.band i).param p).2.2 = 0 ∨ ((A.band i).param p).2.2 = 1 := by
    rcases hp with ⟨hw,ht⟩ | ⟨hw,ht⟩
    · exact .inl ⟨⟨.inl i,p.2,ht⟩,congrArg (A.band i).param (Prod.ext hw.symm rfl)⟩
    · obtain ⟨side,eq⟩ : ∃ side : Base, p.2 = side.coordinate :=
        ht.elim (fun h ↦ ⟨.bottom,h⟩) (fun h ↦ ⟨.top,h⟩)
      have mem : (A.band i).param p ∈ (A.band i).base side :=
        ⟨p.1,hw,congrArg (A.band i).param (Prod.ext rfl eq.symm)⟩
      rw [A.base_eq] at mem
      cases h : A.ends (i,side) with
      | input j => rw [h] at mem; exact .inr (.inl mem.2.2)
      | output j => rw [h] at mem; exact .inr (.inr mem.2.2)
      | coupon q => exact isEmptyElim q
  intro x hx y hy eq
  obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,q,hq,rfl⟩ := mem_iUnion.mp hy
  let x := (A.band i).param p
  let y := (A.band j).param q
  have xs : x ∈ A.support := .inl (.inl (mem_iUnion.mpr ⟨i,p,bandCoreAndBases_subset_square hp,rfl⟩))
  have ys : y ∈ A.support := .inl (.inl (mem_iUnion.mpr ⟨j,q,bandCoreAndBases_subset_square hq,rfl⟩))
  change (x.1,x.2.2) = (y.1,y.2.2) at eq
  have z : x.2.2 = y.2.2 := (Prod.mk.inj eq).2
  have onPlane (hz : x.2.2 = 0 ∨ x.2.2 = 1) : x = y :=
    Prod.ext (Prod.mk.inj eq).1 (Prod.ext
      ((depth_zero_at_end A xs hz).trans (depth_zero_at_end A ys (z ▸ hz)).symm) z)
  rcases classify i hp with ⟨u,hu⟩ | hz
  · rcases classify j hq with ⟨v,hv⟩ | hz
    · have same := injective ((congrArg picture hu).trans (eq.trans (congrArg picture hv).symm) :
          A.location u = A.location v)
      exact hu.symm.trans ((congrArg (fun r : A.CorePoint ↦ A.coreCurve r.1 r.2) same).trans hv)
    · exact onPlane (z.symm ▸ hz)
  · exact onPlane hz

/-- A uniform taper makes the full pictures of all bands embedded and pairwise
disjoint, including at arbitrary free ends and at height extrema. -/
theorem StandardProjection.exists_narrow_disjoint_pictures (D : StandardProjection G)
    (noc : G.surface.coupons = 0) (core : Injective G.surface.location) :
    ∃ W : WidthContraction,
      (∀ i, InjOn (picture ∘ ((W.graph 1 G).surface.band i).param) unitSquare) ∧
      Pairwise fun i j ↦ Disjoint (picture '' ((W.graph 1 G).surface.band i).support)
        (picture '' ((W.graph 1 G).surface.band j).support) := by
  let P (i : Fin G.surface.bands) := picture ∘ (G.surface.band i).param
  have sm (i) : ContDiff ℝ ∞ (P i) := (G.surface.band i).smooth.fst.prodMk (G.surface.band i).smooth.snd.snd
  have inj := picture_injOn_band_core_and_bases noc core
  have rank (i p) (hp : p ∈ bandCoreAndBases) : Injective (fderiv ℝ (P i) p) := by
    obtain ⟨L,hL⟩ := (D.band_blackboard i).isInvertible_fderiv_picture (bandCoreAndBases_subset_square hp)
    exact hL ▸ L.injective
  have joined i p (hp : p ∈ bandCoreAndBases) : (G.surface.band i).param p ∈
      ⋃ j, (G.surface.band j).param '' bandCoreAndBases := mem_iUnion.mpr ⟨i,p,hp,rfl⟩
  have single (i) : InjOn (P i) bandCoreAndBases := fun p hp q hq eq ↦
    (G.surface.band i).embedding (bandCoreAndBases_subset_square hp) (bandCoreAndBases_subset_square hq)
      (inj (joined i p hp) (joined i q hq) eq)
  have disj : Pairwise fun i j ↦ Disjoint (P i '' bandCoreAndBases) (P j '' bandCoreAndBases) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,eq⟩
    have he := inj (joined j q hq) (joined i p hp) eq
    exact disjoint_left.mp (G.surface.disjoint_bands ne)
      ⟨p,bandCoreAndBases_subset_square hp,rfl⟩ ⟨q,bandCoreAndBases_subset_square hq,he⟩
  obtain ⟨W,hW⟩ := exists_embedded_narrow_band_motion (fun i _ ↦ P i) (fun i ↦ (sm i).comp contDiff_snd)
    (fun i _ _ ↦ rank i) (fun i _ _ ↦ single i) (fun _ _ ↦ disj) isOpen_univ (subset_univ _)
  have h := hW 0 (left_mem_Icc.mpr zero_le_one)
  refine ⟨W,h.2.2.1,fun i j ne ↦ ?_⟩
  simp only [SmoothPatch.support,← image_comp]
  exact h.2.2.2 ne

private theorem exists_flattening_of_disjoint_pictures (D : StandardProjection G)
    (inj : ∀ i, InjOn (picture ∘ (G.surface.band i).param) unitSquare)
    (apart : Pairwise fun i j ↦ Disjoint (picture '' (G.surface.band i).support)
      (picture '' (G.surface.band j).support)) :
    ∃ b : DepthTranslation, ∀ i x, x ∈ (G.surface.band i).support → (b.isotopy.endpoint x).2.1 = 0 := by
  classical
  let P i := picture ∘ (G.surface.band i).param
  have sm (i) : ContDiff ℝ ∞ (P i) := (G.surface.band i).smooth.fst.prodMk (G.surface.band i).smooth.snd.snd
  choose inv si left using fun i ↦ exists_smooth_square_inverse (sm i) (inj i) (fun p hp ↦ by
    obtain ⟨L,hL⟩ := (D.band_blackboard i).isInvertible_fderiv_picture hp
    exact hL ▸ L.injective)
  let K (i : Fin G.surface.bands) := picture '' (G.surface.band i).support
  have c (i) : IsCompact (K i) := (G.surface.band i).isCompact_support.image
    (continuous_fst.prodMk continuous_snd.snd)
  let U (i : Fin G.surface.bands) := (⋃ j : {j : Fin G.surface.bands // j ≠ i}, K j.val)ᶜ
  have op i : IsOpen (U i) := (isClosed_iUnion_of_finite fun j : {j : Fin G.surface.bands // j ≠ i} ↦
    (c j.val).isClosed).isOpen_compl
  have sub i : K i ⊆ U i := fun x hx out ↦ (mem_iUnion.mp out).elim
    fun j hj ↦ disjoint_left.mp (apart j.property) hj hx
  choose β sb _ off one using fun i ↦ WidthContraction.exists_smooth_plateau (c i) (op i) (sub i)
  let f (y : ℝ × ℝ) := ∑ i, β i y * ((G.surface.band i).param (inv i y)).2.1
  have sf : ContDiff ℝ ∞ f := ContDiff.sum fun i _ ↦ (sb i).mul (((G.surface.band i).smooth.comp (si i)).snd.fst)
  have hit i x (hx : x ∈ (G.surface.band i).support) : f (picture x) = x.2.1 := by
    have mem : picture x ∈ K i := mem_image_of_mem _ hx
    unfold f
    rw [Finset.sum_eq_single i,(one i _ mem).self_of_nhds,one_mul]
    · obtain ⟨p,hp,rfl⟩ := hx
      exact congrArg (fun p ↦ ((G.surface.band i).param p).2.1) ((left i p hp).self_of_nhds)
    · intro j _ ne
      have out : picture x ∉ tsupport (β j) := fun h ↦ off j h (mem_iUnion.mpr ⟨⟨i,ne.symm⟩,mem⟩)
      simp [image_eq_zero_of_notMem_tsupport out]
    · simp
  obtain ⟨δ,pos,_,bot,top⟩ := G.surface.collars
  let b : DepthTranslation := {
    offset := fun y ↦ -(profile δ y.2 * f y)
    smooth := by unfold profile; fun_prop
    collars := ⟨δ/2,half_pos pos,fun x z h ↦ by
      rcases h with h|h
      · simp [profile_lower pos h.le]
      · simp [profile_upper pos h.le]⟩ }
  refine ⟨b,fun i x hx ↦ ?_⟩
  change x.2.1 + 1 * -(profile δ x.2.2 * f (picture x)) = 0
  rw [one_mul,hit i x hx]
  have xs : x ∈ G.surface.support := .inl (.inl (mem_iUnion.mpr ⟨i,hx⟩))
  have height := G.surface.in_slab x xs
  by_cases low : x.2.2 ≤ δ
  · obtain ⟨j,hj⟩ := (bot x ⟨height.1,low⟩).mp xs
    simp [hj.2.1]
  by_cases high : 1-δ ≤ x.2.2
  · obtain ⟨j,hj⟩ := (top x ⟨high,height.2⟩).mp xs
    simp [hj.2.1]
  simp [profile_middle pos (le_of_not_ge low) (le_of_not_ge high)]

/-- With embedded projected cores and only bands, the entire strip has a
planar representative with the same literal word and isotopy class. -/
theorem StandardProjection.SlicedProjection.exists_planar_of_injective_location (d : D.SlicedProjection)
    (noc : G.surface.coupons = 0) (noa : G.surface.annuli = 0) (core : Injective G.surface.location) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection),
      v.realization = d.realization ∧ v.readWord = d.readWord ∧ ∀ p ∈ H.surface.support, p.2.1 = 0 := by
  obtain ⟨W,inj,apart⟩ := D.exists_narrow_disjoint_pictures noc core
  let A := W.graph 1 G
  let F := W.projection 1 G D
  obtain ⟨b,flat⟩ := exists_flattening_of_disjoint_pictures F inj apart
  let : IsEmpty (Fin A.surface.coupons) := noc ▸ Fin.isEmpty
  let : IsEmpty (Fin A.surface.annuli) := noa ▸ Fin.isEmpty
  let E := b.projectionOfFixedFrames F (fun q ↦ isEmptyElim q)
  obtain ⟨u,_,wu⟩ := W.exists_slicing 1 G D d
  obtain ⟨v,eq,wv⟩ := b.exists_slicedLift E u
  refine ⟨b.lift A,E,v,eq.symm.trans (W.ambientIsotopic_graph 1 G).isotopyClass_eq.symm,
    wv.symm.trans wu,?_⟩
  rintro p ((hp|hp)|hp)
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hp
    exact flat i _ ⟨q,hq,rfl⟩
  · obtain ⟨i,_⟩ := mem_iUnion.mp hp
    exact (isEmptyElim (α := Fin A.surface.annuli) i)
  · obtain ⟨i,_⟩ := mem_iUnion.mp hp
    exact (isEmptyElim (α := Fin A.surface.coupons) i)

/-- Every event-free strip can be flattened globally relative to the boundary. -/
theorem StandardProjection.SlicedProjection.exists_planar_of_events_eq_nil (d : D.SlicedProjection)
    (nil : d.slices.events = []) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (v : E.SlicedProjection),
      v.realization = d.realization ∧ v.readWord = d.readWord ∧ ∀ p ∈ H.surface.support, p.2.1 = 0 :=
  d.exists_planar_of_injective_location (d.coupons_eq_zero_of_events_eq_nil nil)
    (d.annuli_eq_zero_of_events_eq_nil nil) (d.location_injective_of_events_eq_nil nil)

end Turaev94.RibbonGraphs
