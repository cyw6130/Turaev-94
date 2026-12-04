/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.PatchCoordinates
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth extension and ambient realization of patch contractions

Local coordinates on the closed square recover prescribed values on each
patch. A partition of unity extends a smooth family of these values to
ambient space, including the angular seam when the prescription is periodic.

Smooth ambient extensions of the displacement, each supported off the other
patches, give a single small ambient step. The semigroup identity for the
chart contractions makes finitely many equal steps realize their time-one map.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology Manifold

private theorem exists_patch_extension (P : SmoothPatch) (h : ℝ → (ℝ × ℝ) → Space)
    (sm : ContDiff ℝ ∞ (uncurry h))
    (loc : ∀ x ∈ P.support, ∃ (s : Space → ℝ × ℝ) (W : Set Space), W ∈ 𝓝 x ∧
      ContDiffOn ℝ ∞ s W ∧ ∀ y ∈ W, ∀ u ∈ unitSquare, P.param u = y →
        ∀ a ∈ Icc (0 : ℝ) 1, h a (s y) = h a u) :
    ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare, g a (P.param p) = h a p := by
  let c (x : ℝ × Space) : Set Space := {v | ∀ u ∈ unitSquare, P.param u = x.2 →
    x.1 ∈ Icc (0 : ℝ) 1 → v = h x.1 u}
  have cv (x) : Convex ℝ (c x) := by
    intro v hv w hw a b _ _ sum u hu hx ha
    rw [hv u hu hx ha,hw u hu hx ha,← add_smul,sum,one_smul]
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℝ × Space) cv (n := (⊤ : ℕ∞)) (by
    intro x
    by_cases hx : x.2 ∈ P.support
    · obtain ⟨s,W,nb,hs,recover⟩ := loc _ hx
      let U : Set (ℝ × Space) := Prod.snd ⁻¹' W
      have cs : ContDiffOn ℝ ∞ (fun y : ℝ × Space ↦ h y.1 (s y.2)) U :=
        sm.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk (hs.comp contDiff_snd.contDiffOn (fun _ hW ↦ hW)))
      exact ⟨U,continuous_snd.continuousAt.preimage_mem_nhds nb,_,cs.contMDiffOn,
        fun y hy u hu he ha ↦ recover _ hy u hu he _ ha⟩
    · refine ⟨Prod.snd ⁻¹' P.supportᶜ,continuous_snd.continuousAt.preimage_mem_nhds
          (P.isCompact_support.isClosed.isOpen_compl.mem_nhds hx),fun _ ↦ 0,contMDiffOn_const,?_⟩
      exact fun y hy u hu he _ ↦ (hy ⟨u,hu,he⟩).elim)
  exact ⟨curry g,g.contMDiff.contDiff,fun a ha p hp ↦ hg (a,P.param p) p hp rfl ha⟩

/-- Extend a time-dependent field on an embedded rectangle, with exact values
on all four sides and corners. -/
theorem Rectangle.exists_smooth_patch_extension (P : Rectangle) (h : ℝ → (ℝ × ℝ) → Space)
    (sm : ContDiff ℝ ∞ (uncurry h)) :
    ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare, g a (P.param p) = h a p := by
  apply exists_patch_extension _ _ sm
  intro x hx
  obtain ⟨s,W,nb,cs,eq⟩ := P.exists_ambient_coordinates hx
  exact ⟨s,W,nb,cs,fun y hy u hu he a _ ↦ congrArg (h a) (eq y hy u hu he)⟩

/-- Extend a time-dependent field on an annular patch that respects the angular
period on the radial interval. -/
theorem Annulus.exists_smooth_patch_extension (A : Annulus) (h : ℝ → (ℝ × ℝ) → Space)
    (sm : ContDiff ℝ ∞ (uncurry h))
    (period : ∀ a ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, Periodic (fun u ↦ h a (u,r)) 1) :
    ∃ g : ℝ → Space → Space, ContDiff ℝ ∞ (uncurry g) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare, g a (A.param p) = h a p := by
  apply exists_patch_extension _ _ sm
  intro x hx
  obtain ⟨s,W,nb,cs,eq⟩ := A.exists_ambient_coordinates hx
  refine ⟨s,W,nb,cs,?_⟩
  intro y hy u hu he a ha
  obtain ⟨n,hn⟩ := eq y hy u hu he
  exact (congrArg (h a) hn).trans ((period a ha u.2 hu.2).zsmul n u.1)

end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

/-- Realize finitely many supported chart motions in the open slab at once.
The endpoint fixes the complement of the union of their compact supports. -/
theorem AmbientIsotopy.exists_of_patch_semigroups {ι : Type*} [Fintype ι]
    (P : ι → SmoothPatch) (φ : ι → ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (pres : ∀ i a, 0 ≤ a → MapsTo (φ i a) unitSquare unitSquare)
    (start : ∀ i p, φ i 0 p = p)
    (add : ∀ i a b p, φ i a (φ i b p) = φ i (a+b) p)
    (v : ι → ℝ → Space → Space) (smooth : ∀ i, ContDiff ℝ ∞ (uncurry (v i)))
    (K : ι → Set Space) (compact : ∀ i, IsCompact (K i))
    (inside : ∀ i x, x ∈ K i → x.2.2 ∈ Ioo (0 : ℝ) 1)
    (off : ∀ i a x, x ∉ K i → v i a x = 0)
    (disj : ∀ i j, i ≠ j → Disjoint (K i) (P j).support)
    (own : ∀ i a, a ∈ Icc (0 : ℝ) 1 → ∀ p ∈ unitSquare,
      v i a ((P i).param p) = (P i).param (φ i a p) - (P i).param p) :
    ∃ I : AmbientIsotopy, (∀ x, (∀ i, x ∉ K i) → I.endpoint x = x) ∧
      ∀ i p, p ∈ unitSquare → I.endpoint ((P i).param p) = (P i).param (φ i 1 p) := by
  classical
  let f (a : ℝ) (x : Space) := x + ∑ i, (v i a x - v i 0 x)
  have sm : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add (ContDiff.sum fun i _ ↦
    (smooth i).sub ((smooth i).comp (contDiff_const.prodMk contDiff_snd)))
  have outside (a x) (hx : x ∉ ⋃ i, K i) : f a x = x := by
    have h i : x ∉ K i := fun hi ↦ hx (mem_iUnion.mpr ⟨i,hi⟩)
    simp [f,off _ _ _ (h _)]
  have patch (i a) (ha : a ∈ Icc (0 : ℝ) 1) (p) (hp : p ∈ unitSquare) :
      f a ((P i).param p) = (P i).param (φ i a p) := by
    let x := (P i).param p
    have sum : ∑ j, (v j a x - v j 0 x) = v i a x - v i 0 x := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro j _ ne
      have out : x ∉ K j := fun hj ↦ disjoint_left.mp (disj j i ne) hj ⟨p,hp,rfl⟩
      rw [off j a x out,off j 0 x out,sub_self]
    change x + _ = _
    rw [sum,own i a ha p hp,own i 0 ⟨le_rfl,zero_le_one⟩ p hp,start,sub_self,sub_zero]
    abel
  have ev := AmbientIsotopy.eventually_exists_of_compact_family sm (isCompact_iUnion compact)
    (fun x hx ↦ by obtain ⟨i,h⟩ := mem_iUnion.mp hx; exact inside i x h) outside
    (show f 0 = id by funext x; simp [f])
  obtain ⟨n,⟨I,hI,_⟩,hn⟩ := ((tendsto_one_div_atTop_nhds_zero_nat.eventually ev).and
    (eventually_gt_atTop 0)).exists
  let δ : ℝ := 1 / n
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have bd : δ ∈ Icc (0 : ℝ) 1 := ⟨(one_div_pos.mpr pos).le,by simpa only [δ,one_div] using inv_le_one_of_one_le₀ le⟩
  have iter (m : ℕ) : ∃ J : AmbientIsotopy, (∀ x, (∀ i, x ∉ K i) → J.endpoint x = x) ∧
      ∀ i p, p ∈ unitSquare → J.endpoint ((P i).param p) = (P i).param (φ i (m*δ) p) := by
    induction m with
    | zero =>
      exact ⟨.refl,fun _ _ ↦ rfl,fun i p _ ↦ by simp [AmbientIsotopy.refl,AmbientIsotopy.endpoint,start]⟩
    | succ m ih =>
      obtain ⟨J,fix,onP⟩ := ih
      refine ⟨J.trans I,?_,?_⟩
      · intro x hx
        change I.endpoint (J.endpoint x) = x
        rw [fix x hx,hI]
        exact outside _ _ (fun h ↦ (mem_iUnion.mp h).elim fun i hi ↦ hx i hi)
      · intro i p hp
        change I.endpoint (J.endpoint ((P i).param p)) = _
        rw [onP i p hp,hI,patch i δ bd _ (pres i _ (mul_nonneg (Nat.cast_nonneg _) bd.1) hp),add]
        congr 2
        push_cast
        ring
  obtain ⟨J,fix,onP⟩ := iter n
  have eq : (n : ℝ)*δ = 1 := by dsimp [δ]; field_simp
  exact ⟨J,fix,fun i p hp ↦ eq ▸ onP i p hp⟩

end Turaev94.RibbonGraphs
