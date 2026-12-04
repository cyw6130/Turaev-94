/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.WidthSupports
public import Turaev94.RibbonGraphs.Soundness.LocalFlattening
public import Turaev94.RibbonGraphs.Soundness.RegularCuts
import Turaev94.RibbonGraphs.ProjectionProofs.LevelSets

/-!
# Simultaneous depth normalization at a regular cut

At an event-free cut, all the pictures of the core points are distinct. A
single collared ambient isotopy flattens a neighborhood in the full ribbon
patch at each such point. Its depth displacement has support in a prescribed
picture neighborhood of the fiber, allowing it to avoid the coupons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection
open scoped Topology ContDiff

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- Coordinates of the core point in its rectangular or annular patch. -/
noncomputable def chartParameter (p : G.CorePoint) : ℝ × ℝ :=
  match p.1 with
  | .inl _ => (1/2, p.2.val)
  | .inr _ => (p.2.val, 1/2)

theorem chartParameter_mem (p : G.CorePoint) : G.chartParameter p ∈ unitSquare := by
  obtain ⟨b | a, u⟩ := p
  · exact ⟨by norm_num [chartParameter], u.property⟩
  · exact ⟨⟨u.property.1, u.property.2.le⟩, by norm_num [chartParameter]⟩

theorem param_chartParameter (p : G.CorePoint) :
    (G.strandPatch p.1).param (G.chartParameter p) = G.coreCurve p.1 p.2.val := by
  obtain ⟨b | a, u⟩ := p <;> rfl

end RibbonSurface

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- A single ambient depth translation flattens all the ribbon germs along an event-free fiber. -/
theorem StandardProjection.IsGeneric.exists_flattening_at_cut (h : D.IsGeneric)
    {z : ℝ} (hz : z ∈ Ioo 0 1)
    (regular : ∀ e : Event G, e.Occurs → z ∉ Icc (e.lower D) (e.upper D))
    {U : Set (ℝ × ℝ)} (hU : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      U ∈ 𝓝 (G.surface.location p)) :
    ∃ b : DepthTranslation, tsupport b.offset ⊆ U ∧
      ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
        ∀ᶠ q in 𝓝 (G.surface.chartParameter p),
          (b.isotopy.endpoint ((G.surface.strandPatch p.1).param q)).2.1 = 0 := by
  classical
  let F := {p : G.surface.CorePoint // (G.surface.location p).2 = z}
  let : Fintype F := (h.finite_level z).fintype
  let center (i : F) := G.surface.location i.val
  let P (i : F) := G.surface.strandPatch i.val.1
  let u (i : F) := G.surface.chartParameter i.val
  have atCenter (i : F) : picture ((P i).param (u i)) = center i :=
    congrArg picture (G.surface.param_chartParameter i.val)
  have inj : Function.Injective center := fun i j eq ↦ Subtype.ext
    (abscissa_injOn_of_no_event_at_height regular i.property j.property (congrArg Prod.fst eq))
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (lt_min hz.1 (sub_pos.mpr hz.2))
  let strip := {y : ℝ × ℝ | y.2 ∈ Ioo δ (1-δ)}
  have hstrip (i : F) : strip ∈ 𝓝 (center i) := by
    apply continuous_snd.continuousAt.preimage_mem_nhds
    apply Ioo_mem_nhds
    · exact i.property ▸ lt_of_lt_of_le hsmall (min_le_left ..)
    · have small := lt_of_lt_of_le hsmall (min_le_right ..)
      change (G.surface.location i.val).2 < 1-δ
      rw [i.property]
      linarith
  let others (i : F) := center '' {j | j ≠ i}
  have neighborhood (i : F) : (others i)ᶜ ∩ U ∩ strip ∈ 𝓝 (center i) := by
    apply inter_mem _ (hstrip i)
    apply inter_mem _ (hU i.val i.property)
    apply ((Set.toFinite {j : F | j ≠ i}).image center).isClosed.isOpen_compl.mem_nhds
    rintro ⟨j, hji, he⟩
    exact hji (inj he)
  have black (i : F) : (P i).IsBlackboard := by
    obtain ⟨⟨b | a, v⟩, hv⟩ := i
    · exact D.band_blackboard b
    · exact D.annulus_blackboard a
  choose motion supp flat using fun i : F ↦
    (black i).exists_flattening_depthTranslation (G.surface.chartParameter_mem i.val)
      (show ((P i).param (u i)).2.2 ∈ Ioo 0 1 from
        (congrArg Prod.snd (atCenter i)).trans i.property ▸ hz)
      (atCenter i ▸ neighborhood i)
  let offset (y : ℝ × ℝ) := ∑ i : F, (motion i).offset y
  have vanishes {y} (hy : ∀ i, y ∉ tsupport (motion i).offset) : offset y = 0 :=
    Finset.sum_eq_zero (fun i _ ↦ image_eq_zero_of_notMem_tsupport (hy i))
  let total : DepthTranslation := {
    offset := offset
    smooth := ContDiff.sum fun i _ ↦ (motion i).smooth
    collars := ⟨δ, hδ, fun x w hw ↦ vanishes fun i hi ↦ by
      have hmem := (supp i hi).2
      exact hw.elim (fun lo ↦ lo.asymm hmem.1) (fun up ↦ up.asymm hmem.2)⟩ }
  have combined : tsupport offset ⊆ ⋃ i, tsupport (motion i).offset := by
    apply closure_minimal _ (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    intro y hy
    by_contra hout
    exact hy (vanishes fun i hi ↦ hout (mem_iUnion.mpr ⟨i, hi⟩))
  refine ⟨total, combined.trans (iUnion_subset fun i y hy ↦ (supp i hy).1.2), fun p hp ↦ ?_⟩
  let i : F := ⟨p, hp⟩
  have except (j : F) (hne : j ≠ i) : center i ∉ tsupport (motion j).offset := fun hj ↦
    (supp j hj).1.1 ⟨i, Ne.symm hne, rfl⟩
  have localSum : ∀ᶠ y in 𝓝 (center i), offset y = (motion i).offset y := by
    have all : ∀ j : F, ∀ᶠ y in 𝓝 (center i), j ≠ i → (motion j).offset y = 0 := by
      intro j
      by_cases eq : j = i
      · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
      · exact (notMem_tsupport_iff_eventuallyEq.mp (except j eq)).mono fun _ hy _ ↦ hy
    filter_upwards [eventually_all.mpr all] with y hy
    exact Finset.sum_eq_single i (fun j _ hj ↦ hy j hj) (fun h ↦ (h (Finset.mem_univ i)).elim)
  have pic : Continuous (picture ∘ (P i).param) :=
    (continuous_fst.prodMk continuous_snd.snd).comp (P i).smooth.continuous
  have tend : Tendsto (picture ∘ (P i).param) (𝓝 (u i)) (𝓝 (center i)) := by
    rw [← atCenter i]
    exact pic.continuousAt
  filter_upwards [flat i, tend.eventually localSum] with q hflat hsum
  change ((P i).param q).2.1 + 1 * offset (picture ((P i).param q)) = 0
  simp only [Function.comp_apply] at hsum
  rw [hsum]
  exact hflat

end Turaev94.RibbonGraphs
