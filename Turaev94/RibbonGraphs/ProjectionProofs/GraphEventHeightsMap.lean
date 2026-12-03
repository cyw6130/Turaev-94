/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsNeighborhoods
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsCompression
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Simultaneous vertical compression of coupon frames

Each displacement is supported in its own compact rectangle. The horizontal
cutoff is constant on any affected core germ. Consequently the combined map
is an increasing change of height along each such germ and is the identity
near every marked point.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set Filter Function CategoryTheory
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- A compact subset of the open slab has positive distance from both boundary levels. -/
theorem exists_collar_width {K : Set ℝ} (hk : IsCompact K) (inside : K ⊆ Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ < z ∧ z < 1-δ := by
  have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K, δ < z ∧ z < 1-δ := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    exact ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))).mem_nhds
        (show (0 : ℝ) < z ∧ z < 1-0 by simpa using inside hz)
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists

/-- Compress all frames into the chosen open target intervals. At every core
germ this map depends only on height and has positive derivative. -/
theorem exists_coupon_height_map (D : StandardProjection G) {B : Set (ℝ × ℝ)}
    (finite : B.Finite) (off : ∀ q, Disjoint (D.frame q).rectangle B)
    (c : Fin G.surface.coupons → ℝ) (V : Fin G.surface.coupons → Set ℝ)
    (centers : ∀ q, c q ∈ Icc (D.frame q).bottom (D.frame q).top) (target : ∀ q, V q ∈ 𝓝 (c q)) :
    ∃ (h : ℝ → ℝ → ℝ) (g : Fin G.surface.coupons → ℝ → ℝ), ContDiff ℝ ∞ (uncurry h) ∧
      (∀ x z, 0 < deriv (h x) z) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x z, z ≤ δ ∨ 1-δ ≤ z → h x z = z) ∧
      (∀ q, Continuous (g q) ∧ StrictMono (g q) ∧
        MapsTo (g q) (Icc (D.frame q).bottom (D.frame q).top) (V q) ∧
        ∀ p ∈ (D.frame q).rectangle, h p.1 p.2 = g q p.2) ∧
      (∀ b ∈ B, uncurry h =ᶠ[𝓝 b] Prod.snd) ∧
      ∀ p : G.surface.CorePoint, ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ z, 0 < deriv k z) ∧
        uncurry h =ᶠ[𝓝 (G.surface.location p)] fun b ↦ k b.2 := by
  classical
  let F := D.frame
  obtain ⟨X,Y,region,ds⟩ := D.exists_coupon_product_neighborhoods finite off
  choose β A βsm βunit hA Asub βzero βone using fun q ↦
    exists_unit_plateau (region q).1 (region q).2.2.1
  choose g K gs gp hK Ksub gf gm using fun q ↦
    exists_increasing_height_compression (centers q) (region q).2.1 (region q).2.2.2.1 (target q)
  let T q := A q ×ˢ K q
  have sub q : T q ⊆ X q ×ˢ Y q := prod_mono (Asub q) (Ksub q)
  have closed q : IsClosed (T q) := (hA q).isClosed.prod (hK q).isClosed
  let d q (p : ℝ × ℝ) := β q p.1 * (g q p.2 - p.2)
  have dsm q : ContDiff ℝ ∞ (d q) := ((βsm q).comp contDiff_fst).mul
    (((gs q).comp contDiff_snd).sub contDiff_snd)
  have zero q (b : ℝ × ℝ) (hb : b ∉ T q) : d q b = 0 := by
    by_cases hx : b.1 ∈ A q
    · have hz : b.2 ∉ K q := fun hz ↦ hb ⟨hx,hz⟩
      simp [d,gf q hz]
    · simp [d,βzero q _ hx]
  let h (x z : ℝ) := z + ∑ q, d q (x,z)
  have oneGerm (b : ℝ × ℝ) (q) (rest : ∀ i, i ≠ q → b ∉ T i) :
      uncurry h =ᶠ[𝓝 b] fun p ↦ p.2 + d q p := by
    have ev i : ∀ᶠ p in 𝓝 b, i ≠ q → d i p = 0 := by
      by_cases eq : i = q
      · exact Eventually.of_forall fun _ hn ↦ (hn eq).elim
      · filter_upwards [(closed i).isOpen_compl.mem_nhds (rest i eq)] with p hp _
        exact zero i p hp
    filter_upwards [eventually_all.mpr ev] with p hp
    exact congrArg (p.2 + ·) (Finset.sum_eq_single q (fun i _ ne ↦ hp i ne) (by simp))
  have noGerm (b : ℝ × ℝ) (outside : ∀ i, b ∉ T i) : uncurry h =ᶠ[𝓝 b] Prod.snd := by
    have ev i : ∀ᶠ p in 𝓝 b, d i p = 0 := by
      filter_upwards [(closed i).isOpen_compl.mem_nhds (outside i)] with p hp
      exact zero i p hp
    filter_upwards [eventually_all.mpr ev] with p hp
    simp only [uncurry,h,hp,Finset.sum_const_zero,add_zero]
  have rest {q b} (hit : b ∈ X q ×ˢ Y q) (i) (ne : i ≠ q) : b ∉ T i :=
    fun hi ↦ disjoint_left.mp (ds ne.symm) hit (sub i hi)
  have fullGerm {q b} (hit : b ∈ X q ×ˢ Y q) (hx : b.1 ∈ Icc (F q).left (F q).right) :
      uncurry h =ᶠ[𝓝 b] fun p ↦ g q p.2 := by
    filter_upwards [oneGerm b q (rest hit),continuous_fst.continuousAt.eventually (βone q _ hx)] with p hp hb
    rw [hp]
    simp [d,hb]
  refine ⟨h,g,contDiff_snd.add (ContDiff.sum fun q _ ↦ dsm q),?_,?_,?_,?_,?_⟩
  · intro x z
    by_cases hit : ∃ q, (x,z) ∈ T q
    · obtain ⟨q,hq⟩ := hit
      have germ := (continuous_const.prodMk continuous_id).continuousAt.eventually
        (oneGerm (x,z) q (rest (sub q hq)))
      have eq : h x =ᶠ[𝓝 z] fun y ↦ y + β q x * (g q y-y) := germ
      have df := (hasDerivAt_id z).add
        ((((gs q).differentiable (by decide) z).hasDerivAt.sub (hasDerivAt_id z)).const_mul (β q x))
      have dd : deriv (fun y ↦ y + β q x * (g q y-y)) z = 1 + β q x * (deriv (g q) z-1) := df.deriv
      rw [eq.deriv_eq,dd]
      rcases (βunit q x).1.eq_or_lt with e | lt
      · rw [← e]; norm_num
      · nlinarith only [(βunit q x).2,mul_pos lt (gp q z)]
    · have eq : h x =ᶠ[𝓝 z] id := (continuous_const.prodMk continuous_id).continuousAt.eventually
          (noGerm (x,z) (not_exists.mp hit))
      simp [eq.deriv_eq]
  · obtain ⟨δ,hδ,hk⟩ := exists_collar_width (isCompact_iUnion hK)
        (iUnion_subset fun q ↦ (Ksub q).trans (region q).2.2.2.2.1)
    exact ⟨δ,hδ,fun x z hz ↦ (noGerm (x,z) fun i hi ↦
      hz.elim (hk z (mem_iUnion.mpr ⟨i,hi.2⟩)).1.not_ge (hk z (mem_iUnion.mpr ⟨i,hi.2⟩)).2.not_ge).self_of_nhds⟩
  · intro q
    exact ⟨(gs q).continuous,strictMono_of_deriv_pos (gp q),gm q,fun p hp ↦
      (fullGerm ⟨(region q).2.2.1 hp.1,(region q).2.2.2.1 hp.2⟩ hp.1).self_of_nhds⟩
  · exact fun b hb ↦ noGerm b fun i hi ↦ disjoint_left.mp (region i).2.2.2.2.2.1 (sub i hi) hb
  · intro p
    by_cases hit : ∃ q, G.surface.location p ∈ T q
    · obtain ⟨q,hq⟩ := hit
      exact ⟨g q,gs q,gp q,fullGerm (sub q hq) (Ioo_subset_Icc_self ((region q).2.2.2.2.2.2 p (sub q hq)))⟩
    · exact ⟨id,contDiff_id,fun _ ↦ by simp,noGerm _ (not_exists.mp hit)⟩

end Turaev94.RibbonGraphs.StandardProjection
