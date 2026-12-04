/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.StripReconstruction.PatchExtension
import Turaev94.RibbonGraphs.StripReconstruction.PatchIsotopy
import Mathlib.Topology.Connected.PathConnected

/-!
# Relative extension of a motion of ribbon rectangles

At a fixed time, extend the displacements of the individual rectangles and cut
them off near their moving parts. Small changes of time give ambient isotopies.
Connectedness then identifies the two endpoint configurations.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped ContDiff Topology

/-- Extend a smooth motion of disjoint embedded rectangles in the slab. The
closed material subsets contain all motion and stay away from the boundary
planes and a prescribed closed set, which the endpoint fixes pointwise. -/
theorem exists_isotopy_of_rectangle_motion {ι : Type*} [Fintype ι]
    (P : ι → ℝ → (ℝ × ℝ) → Space) (smooth : ∀ i, ContDiff ℝ ∞ (uncurry (P i)))
    (imm : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ p ∈ unitSquare, Injective (fderiv ℝ (P i a) p))
    (emb : ∀ i a, a ∈ Icc (0:ℝ) 1 → InjOn (P i a) unitSquare)
    (disj : ∀ a ∈ Icc (0:ℝ) 1, Pairwise fun i j ↦
      Disjoint (P i a '' unitSquare) (P j a '' unitSquare))
    (inside : ∀ i a, a ∈ Icc (0:ℝ) 1 → MapsTo (P i a) unitSquare slab)
    (O : Set Space) (closed : IsClosed O) (oslab : O ⊆ slab)
    (K : ι → Set (ℝ × ℝ)) (compact : ∀ i, IsCompact (K i)) (sub : ∀ i, K i ⊆ unitSquare)
    (free : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ p ∈ K i,
      (P i a p).2.2 ∈ Ioo (0:ℝ) 1 ∧ P i a p ∉ O)
    (fixed : ∀ i a, a ∈ Icc (0:ℝ) 1 → ∀ p ∈ unitSquare, p ∉ K i → P i a p = P i 0 p) :
    ∃ I : AmbientIsotopy, EqOn I.endpoint id O ∧
      ∀ i, EqOn (I.endpoint ∘ P i 0) (P i 1) unitSquare := by
  classical
  let R (a b : ℝ) := ∃ I : AmbientIsotopy, EqOn I.endpoint id O ∧
    ∀ i, EqOn (I.endpoint ∘ P i a) (P i b) unitSquare
  have near (a : ℝ) (ha : a ∈ Icc 0 1) : ∀ᶠ b in 𝓝[Icc (0:ℝ) 1] a, R a b := by
    let A (i : ι) : Rectangle :=
      { param := P i a, smooth := (smooth i).comp (contDiff_const.prodMk contDiff_id)
        immersion := imm i a ha, embedding := emb i a ha }
    let U (i : ι) := ((fun x : Space ↦ x.2.2) ⁻¹' Ioo 0 1 ∩ Oᶜ) ∩
      (⋃ j : {j : ι // j ≠ i}, (A j.val).support)ᶜ
    have openU (i) : IsOpen (U i) := ((isOpen_Ioo.preimage continuous_snd.snd).inter
      closed.isOpen_compl).inter (isClosed_iUnion_of_finite
        (fun j : {j : ι // j ≠ i} ↦ (A j.val).isCompact_support.isClosed)).isOpen_compl
    have subsetU (i) : P i a '' K i ⊆ U i := by
      rintro _ ⟨p,hp,rfl⟩
      refine ⟨free i a ha p hp,?_⟩
      rintro other
      obtain ⟨j,hj⟩ := mem_iUnion.mp other
      exact disjoint_left.mp (disj a ha j.property) hj ⟨p,sub i hp,rfl⟩
    choose β sβ cβ off one using fun i ↦ WidthContraction.exists_smooth_plateau
      ((compact i).image (A i).smooth.continuous) (openU i) (subsetU i)
    choose g sg agree using fun i ↦ WidthContraction.exists_rectangle_extension (A i) (P i) (smooth i)
    let v (i : ι) (b : ℝ) (x : Space) := β i x • (g i b x - g i a x)
    let F (h : ℝ) (x : Space) := x + ∑ i, v i (a+h) x
    have sf : ContDiff ℝ ∞ (uncurry F) := contDiff_snd.add (ContDiff.sum fun i _ ↦
      ((sβ i).comp contDiff_snd).smul (((sg i).comp
        ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)).sub
          ((sg i).comp (contDiff_const.prodMk contDiff_snd))))
    let T := ⋃ i, tsupport (β i)
    have away (h x) (hx : x ∉ T) : F h x = x := by
      have zero (i) := image_eq_zero_of_notMem_tsupport (f := β i)
        (fun hi ↦ hx (mem_iUnion.mpr ⟨i,hi⟩))
      simp [F,v,zero]
    have small := WidthContraction.eventually_exists_of_compact_family sf (isCompact_iUnion cβ)
      (fun h x hx ↦ away h x (fun ht ↦ by
        obtain ⟨i,hi⟩ := mem_iUnion.mp ht
        exact hx.elim (off i hi).1.1.1.ne' (off i hi).1.1.2.ne)) away
      (show F 0 = id by funext x; simp [F,v])
    have shift : Tendsto (fun b : ℝ ↦ b-a) (𝓝[Icc (0:ℝ) 1] a) (𝓝 0) := by
      have h : Tendsto (fun b : ℝ ↦ b-a) (𝓝[Icc (0:ℝ) 1] a) (𝓝 (a-a)) :=
        (continuous_id.sub continuous_const).continuousWithinAt
      simpa only [sub_self] using h
    filter_upwards [shift.eventually small,self_mem_nhdsWithin] with b hb htime
    obtain ⟨I,move,_⟩ := hb
    refine ⟨I,fun x hx ↦ move ▸ away _ x (fun ht ↦ by
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact (off i hi).1.2 hx),fun i p hp ↦ ?_⟩
    let x := P i a p
    change I.endpoint x = _
    rw [move]
    change x + ∑ j, v j (a+(b-a)) x = _
    rw [add_sub_cancel,Finset.sum_eq_single i]
    · change x + β i x • (g i b x - g i a x) = _
      rw [agree i b htime p hp,agree i a ha p hp]
      by_cases hk : p ∈ K i
      · rw [(one i x ⟨p,hk,rfl⟩).self_of_nhds,one_smul]
        exact add_sub_cancel _ _
      · rw [fixed i b htime p hp hk,← fixed i a ha p hp hk,sub_self,smul_zero,add_zero]
    · intro j _ ne
      have out : x ∉ tsupport (β j) := fun h ↦ (off j h).2
        (mem_iUnion.mpr ⟨⟨i,ne.symm⟩,⟨p,hp,rfl⟩⟩)
      simp only [v,image_eq_zero_of_notMem_tsupport out,zero_smul]
    · simp
  apply isPreconnected_Icc.induction₂' R _ _ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · intro a ha
    filter_upwards [near a ha] with b hb
    obtain ⟨I,fix,move⟩ := hb
    refine ⟨⟨I,fix,move⟩,I.symm,fun x hx ↦ ?_,fun i p hp ↦ ?_⟩
    · change I.backward (1,x) = x
      conv_lhs => rw [← show I.endpoint x = x from fix hx]
      exact I.left_inv 1 ⟨zero_le_one,le_rfl⟩ _ (oslab hx)
    · change I.backward (1,P i b p) = _
      rw [← move i hp]
      exact I.left_inv 1 ⟨zero_le_one,le_rfl⟩ _ (inside i a ha hp)
  · rintro a _ b _ c _ ⟨I,fi,mi⟩ ⟨J,fj,mj⟩
    exact ⟨I.trans J,fun x hx ↦ (congrArg J.endpoint (fi hx)).trans (fj hx),
      fun i p hp ↦ (congrArg J.endpoint (mi i hp)).trans (mj i hp)⟩

end Turaev94.RibbonGraphs
