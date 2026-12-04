/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.RegularBandCores
public import Turaev94.RibbonGraphs.StripReconstruction.AlignedSlicing
import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
import Turaev94.RibbonGraphs.StripReconstruction.PatchExtension
import Turaev94.RibbonGraphs.StripReconstruction.PatchIsotopy

/-!
# Ambient interpolation of ordered height graphs

For finitely many compact pieces translated horizontally at each height, disjointness
at every intermediate time allows the translations to extend to the slab. At a fixed
time choose separate smooth cutoffs and realize a small time step. Connectedness of
the time interval then supplies the endpoint isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Function Filter CategoryTheory StandardProjection
open scoped ContDiff Topology

/-- Extend a linear interpolation of disjoint compact pieces whose horizontal and
depth displacements depend smoothly on height and vanish at the boundary planes. -/
theorem exists_isotopy_of_disjoint_height_translations {ι : Type*} [Fintype ι]
    (K : ι → Set Space) (compact : ∀ i, IsCompact (K i)) (inside : ∀ i, K i ⊆ slab)
    (v : ι → ℝ → Space) (smooth : ∀ i, ContDiff ℝ ∞ (v i))
    (horizontal : ∀ i z, (v i z).2.2 = 0)
    (boundary : ∀ i, v i 0 = 0 ∧ v i 1 = 0)
    (disjoint : ∀ t ∈ Icc (0:ℝ) 1, Pairwise (fun i j ↦ Disjoint
      ((fun p : Space ↦ p + t • v i p.2.2) '' K i) ((fun p : Space ↦ p + t • v j p.2.2) '' K j))) :
    ∃ I : AmbientIsotopy, ∀ i p, p ∈ K i → I.endpoint p = p + v i p.2.2 := by
  classical
  let path (a : ℝ) (i : ι) (p : Space) := p + a • v i p.2.2
  have height (a i p) : (path a i p).2.2 = p.2.2 := by
    change p.2.2 + a * (v i p.2.2).2.2 = _
    rw [horizontal,mul_zero,add_zero]
  let R (a b : ℝ) := ∃ I : AmbientIsotopy, ∀ i p, p ∈ K i → I.endpoint (path a i p) = path b i p
  have near (a : ℝ) (ha : a ∈ Icc 0 1) : ∀ᶠ b in 𝓝[Icc (0:ℝ) 1] a, R a b := by
    let A (i : ι) := path a i '' K i
    have ca (i) : IsCompact (A i) := (compact i).image
      (continuous_id.add ((continuous_const (y := a)).smul ((smooth i).continuous.comp continuous_snd.snd)))
    let U (i : ι) := (⋃ j : {j : ι // j ≠ i}, A j.val)ᶜ
    have openU (i) : IsOpen (U i) := (isClosed_iUnion_of_finite (fun j : {j : ι // j ≠ i} ↦ (ca j.val).isClosed)).isOpen_compl
    have sub (i) : A i ⊆ U i := by
      intro p hp h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (disjoint a ha j.property) hj hp
    choose β sβ cβ off one using fun i ↦ WidthContraction.exists_smooth_plateau (ca i) (openU i) (sub i)
    let vel (p : Space) := ∑ i, β i p • v i p.2.2
    have sv : ContDiff ℝ ∞ vel := ContDiff.sum (fun i _ ↦ (sβ i).smul ((smooth i).comp contDiff_snd.snd))
    have atPiece (i) (p) (hp : p ∈ A i) : vel p = v i p.2.2 := by
      unfold vel
      rw [Finset.sum_eq_single i, (one i p hp).self_of_nhds, one_smul]
      · intro j _ ne
        have out : p ∉ tsupport (β j) := fun h ↦ off j h (mem_iUnion.mpr ⟨⟨i,ne.symm⟩,hp⟩)
        rw [image_eq_zero_of_notMem_tsupport out,zero_smul]
      · simp
    let F (h : ℝ) (p : Space) := p + h • vel p
    have sf : ContDiff ℝ ∞ (uncurry F) := contDiff_snd.add (contDiff_fst.smul (sv.comp contDiff_snd))
    have fixed (h : ℝ) (p : Space) (hp : p.2.2 = 0 ∨ p.2.2 = 1) : F h p = p := by
      rcases hp with hz|hz <;> simp [F,vel,hz,boundary]
    have small := WidthContraction.eventually_exists_of_compact_family sf (isCompact_iUnion cβ) fixed
      (fun h p hp ↦ by
        have out (i) : p ∉ tsupport (β i) := fun h ↦ hp (mem_iUnion.mpr ⟨i,h⟩)
        simp [F,vel,fun i ↦ image_eq_zero_of_notMem_tsupport (out i)])
      (show F 0 = id by funext p; simp [F])
    have shift : Tendsto (fun b : ℝ ↦ b-a) (𝓝[Icc (0:ℝ) 1] a) (𝓝 0) := by
      have h : Tendsto (fun b : ℝ ↦ b-a) (𝓝[Icc (0:ℝ) 1] a) (𝓝 (a-a)) :=
        (continuous_id.sub continuous_const).continuousWithinAt
      simpa only [sub_self] using h
    filter_upwards [shift.eventually small] with b hb
    obtain ⟨I,hI,_⟩ := hb
    refine ⟨I,fun i p hp ↦ ?_⟩
    rw [hI]
    change path a i p + (b-a) • vel (path a i p) = _
    rw [atPiece i _ (mem_image_of_mem _ hp),height]
    simp only [path, sub_smul]
    abel
  have all := isPreconnected_Icc.induction₂' R (fun a ha ↦ by
    filter_upwards [near a ha] with b hb
    obtain ⟨I,m⟩ := hb
    refine ⟨⟨I,m⟩,I.symm,fun i p hp ↦ ?_⟩
    change I.backward (1,path b i p) = _
    rw [← m i p hp]
    exact I.left_inv 1 ⟨zero_le_one, le_rfl⟩ _ (show (path a i p).2.2 ∈ Icc 0 1 by
      rw [height]; exact inside i hp))
    (fun _ _ _ _ _ _ ⟨I,m⟩ ⟨J,n⟩ ↦ ⟨I.trans J,fun i p hp ↦
      (congrArg J.endpoint (m i p hp)).trans (n i p hp)⟩)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  obtain ⟨I,hI⟩ := all
  exact ⟨I,fun i p hp ↦ by simpa only [path,zero_smul,one_smul,add_zero] using hI i p hp⟩

/-- Straighten the space curves of an event-free strip, relative to both boundary
planes, after centering the material endpoints by reparametrization. -/
theorem StandardProjection.SlicedProjection.exists_isotopy_vertical_cores_of_events_eq_nil
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}
    (d : D.SlicedProjection) (empty : d.slices.events = []) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H) (u : E.SlicedProjection)
      (I : AmbientIsotopy) (e : Fin s.length ≃ Fin H.surface.bands),
      u.realization = d.realization ∧ u.readWord = d.readWord ∧
      ∀ i a, a ∈ Icc (0:ℝ) 1 → I.endpoint (H.surface.coreCurve (.inl (e i)) a) =
        ((i.val : ℝ)+1,0,H.surface.heightFunction (.inl (e i)) a) := by
  obtain ⟨H,E,u,_,matchH,word,extents,center⟩ := d.exists_slicing_aligned_free_ends
  have nil : u.slices.events = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [SlicedProjection.eventExtents,List.length_map,empty,List.length_nil] using
      congrArg List.length extents
  have eqBoundary {a b : List (SignedColor C)} (S : Slices E a b) (h : S.events = []) : a = b := by
    cases S with
    | vertical => rfl
    | step => cases h
  obtain rfl := eqBoundary u.slices nil
  obtain ⟨e,γ,sm,core,order,ends⟩ := u.exists_ordered_band_graphs_of_events_eq_nil nil
  let vel (i : Fin s.length) (z : ℝ) : Space := ((i.val:ℝ)+1-(γ i z).1,-(γ i z).2.1,0)
  let K (i : Fin s.length) := γ i '' Icc 0 1
  have smooth (i) : ContDiff ℝ ∞ (vel i) :=
    (contDiff_const.sub (sm i).fst).prodMk ((sm i).snd.fst.neg.prodMk contDiff_const)
  have fix (i) (side : Base) (j : Fin (side.slots s.length s.length)) (eq : i.val = j.val) :
      vel i side.coordinate = 0 := by
    have h := (ends i side j eq).trans (center side j)
    simp only [vel,h,eq,sub_self,neg_zero]
    rfl
  have disj (a : ℝ) (ha : a ∈ Icc 0 1) : Pairwise fun i j ↦ Disjoint
      ((fun p : Space ↦ p+a • vel i p.2.2) '' K i) ((fun p : Space ↦ p+a • vel j p.2.2) '' K j) := by
    have lt {i j : Fin s.length} (hij : i < j) (z : ℝ) (hz : z ∈ Icc 0 1) :
        (γ i z).1 + a*((i.val:ℝ)+1-(γ i z).1) < (γ j z).1 + a*((j.val:ℝ)+1-(γ j z).1) := by
      have x := (order z hz).2 hij
      have y : (i.val:ℝ)+1 < (j.val:ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right hij 1
      rcases ha.2.lt_or_eq with less | rfl
      · nlinarith only [mul_pos (sub_pos.mpr less) (sub_pos.mpr x),
          mul_nonneg ha.1 (sub_nonneg.mpr y.le)]
      · linarith only [y]
    intro i j ne
    apply disjoint_left.mpr
    rintro p ⟨_,⟨z,hz,rfl⟩,rfl⟩ ⟨_,⟨w,hw,rfl⟩,eq⟩
    have he := congrArg (fun q : Space ↦ q.2.2) eq
    change (γ j w).2.2+a*0 = (γ i z).2.2+a*0 at he
    have wz : w = z := ((order w hw).1 j).symm.trans ((add_right_cancel he).trans ((order z hz).1 i))
    subst w
    have hx := congrArg Prod.fst eq
    change (γ j z).1 + a*((j.val:ℝ)+1-(γ j (γ j z).2.2).1) =
      (γ i z).1 + a*((i.val:ℝ)+1-(γ i (γ i z).2.2).1) at hx
    rw [(order z hz).1 j,(order z hz).1 i] at hx
    exact (lt_or_gt_of_ne ne).elim (fun h ↦ (lt h z hz).ne' hx) (fun h ↦ (lt h z hz).ne hx)
  obtain ⟨I,move⟩ := exists_isotopy_of_disjoint_height_translations K
    (fun i ↦ isCompact_Icc.image (sm i).continuous)
    (fun i _ ⟨z,hz,he⟩ ↦ he ▸ (show (γ i z).2.2 ∈ Icc 0 1 by rw [(order z hz).1 i]; exact hz))
    vel smooth (fun _ _ ↦ rfl) (fun i ↦ ⟨fix i .bottom i rfl,fix i .top i rfl⟩) disj
  have iso : AmbientIsotopic G H := ⟨AmbientIsotopy.refl,matchH⟩
  refine ⟨H,E,u,I,e,iso.isotopyClass_eq.symm,word,fun i a ha ↦ ?_⟩
  let z := H.surface.heightFunction (.inl (e i)) a
  have hz : z ∈ Icc 0 1 := H.surface.in_slab _ (H.surface.core_mem_support ⟨.inl (e i),a,ha⟩)
  rw [← core i a ha,move i _ (mem_image_of_mem _ hz)]
  change γ i z + vel i (γ i z).2.2 = _
  rw [(order z hz).1 i]
  ext <;> simp [vel,(order z hz).1 i]
  rfl

end Turaev94.RibbonGraphs
