/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.BraidStrips
public import Turaev94.RibbonGraphs.Completeness.DepthTranslation
import Turaev94.RibbonGraphs.RealizationProofs.PlacementIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straightening full horizontal braid intervals at a cut

A horizontal shear separates the intervals in their projection. A depth
translation then puts them at distinct depths, where a second horizontal
shear can place them at prescribed slots. A final depth translation puts
every interval in the picture plane. All four motions can be supported in
a prescribed open height interval about the cut.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.BraidStrips

open Set Filter LateralPlacement
open scoped Topology ContDiff

noncomputable section

private theorem smooth_plateau {S T : Set ℝ} (hS : IsClosed S) (hT : IsClosed T)
    (hd : Disjoint S T) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y = 0) ∧ ∀ x ∈ T, ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨g, hg, _, hz, ho⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤) hS hT hd
  refine ⟨fun x ↦ Real.smoothTransition (3 * g x - 1),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg).sub contDiff_const), ?_, ?_⟩
  · intro x hx
    have h : g x < 1/3 := by rw [(hz x).mp hx]; norm_num
    filter_upwards [hg.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by change g y < 1/3 at hy; linarith)
  · intro x hx
    have h : 2/3 < g x := by rw [(ho x).mp hx]; norm_num
    filter_upwards [hg.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact Real.smoothTransition.one_of_one_le (by change 2/3 < g y at hy; linarith)

private theorem exists_offset {n : ℕ} (c : ℝ) (x : Fin n → ℝ × ℝ → ℝ)
    (hx : ∀ i, Continuous (x i))
    (disj : Pairwise fun i j ↦ Disjoint ((fun u ↦ x i (c,u)) '' Icc 0 1)
      ((fun u ↦ x j (c,u)) '' Icc 0 1))
    (v : Fin n → ℝ → ℝ) (hv : ∀ i, ContDiff ℝ ∞ (v i)) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧
      ∀ᶠ z in 𝓝 c, ∀ i u, u ∈ Icc 0 1 → F (x i (z,u),z) = v i z := by
  classical
  let S (i : Fin n) := (fun u ↦ x i (c,u)) '' Icc 0 1
  have closed (i) : IsClosed (S i) :=
    (isCompact_Icc.image ((hx i).comp (continuous_const.prodMk continuous_id))).isClosed
  let T (i : Fin n) := ⋃ j : {j : Fin n // j ≠ i}, S j.val
  have sep (i) : Disjoint (T i) (S i) :=
    disjoint_iUnion_left.mpr (fun j ↦ disj j.property)
  choose f hf zero one using fun i ↦ smooth_plateau
    (isClosed_iUnion_of_finite fun j : {j : Fin n // j ≠ i} ↦ closed j.val) (closed i) (sep i)
  have localValue (i j : Fin n) : ∀ᶠ z in 𝓝 c, ∀ u ∈ Icc (0 : ℝ) 1,
      f i (x j (z,u)) = if j = i then 1 else 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have mem : x j (c,u) ∈ S j := ⟨u,hu,rfl⟩
    by_cases h : j = i
    · subst j
      exact ((hx i).continuousAt.tendsto.eventually (one i _ mem)).mono
        fun _ h ↦ h.trans (ite_eq_left rfl).symm
    · have hT : x j (c,u) ∈ T i := mem_iUnion.mpr ⟨⟨j,h⟩,mem⟩
      exact ((hx j).continuousAt.tendsto.eventually (zero i _ hT)).mono
        fun _ hz ↦ hz.trans (ite_eq_right h).symm
  refine ⟨fun p ↦ ∑ i, f i p.1 * v i p.2,
    ContDiff.sum (fun i _ ↦ ((hf i).comp contDiff_fst).mul ((hv i).comp contDiff_snd)), ?_⟩
  filter_upwards [eventually_all.mpr fun i ↦ eventually_all.mpr (localValue i)] with z hz
  intro i u hu
  simp only [hz _ _ u hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- A shear parallel to the picture axis separates the full projected intervals at any slab height. -/
private theorem exists_separating_shear {n : ℕ} (B : BraidStrips n) {c : ℝ} (hc : c ∈ Icc 0 1) :
    ∃ k : ℝ, Pairwise fun i j : Fin n ↦
      let a (i : Fin n) := i.val + B.horizontal i c + k * B.depth i c
      a i + 1/5 < a j ∨ a j + 1/5 < a i := by
  let x (i : Fin n) : ℝ := i.val + B.horizontal i c
  let y (i : Fin n) := B.depth i c
  have eventually_lt (i j : Fin n) (h : y i < y j) :
      ∀ᶠ k : ℝ in atTop, x i + k*y i + 1/5 < x j + k*y j := by
    filter_upwards [eventually_gt_atTop ((x i + 1/5 - x j) / (y j-y i))] with k hk
    have lt := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
    linarith only [lt]
  have each (i j : Fin n) : ∀ᶠ k : ℝ in atTop, i ≠ j →
      x i + k*y i + 1/5 < x j + k*y j ∨ x j + k*y j + 1/5 < x i + k*y i := by
    rcases lt_trichotomy (y i) (y j) with h | h | h
    · exact (eventually_lt i j h).mono fun _ hk _ ↦ Or.inl hk
    · apply Eventually.of_forall
      intro k hij
      obtain lt | lt := B.separated i j hij c hc h <;> change _ < _ at lt
      · exact Or.inl (by rw [h]; dsimp [x]; linarith)
      · exact Or.inr (by rw [h]; dsimp [x]; linarith)
    · exact (eventually_lt j i h).mono fun _ hk _ ↦ Or.inr hk
  exact (eventually_all.mpr fun i ↦ eventually_all.mpr (each i)).exists

private theorem horizontal_motion (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (h₀ : ∀ x, F (x,0) = 0) (h₁ : ∀ x, F (x,1) = 0) :
    ∃ I : AmbientIsotopy, ∀ τ p, I.forward (τ,p) = (p.1 + τ * F p.2,p.2) := by
  exact ⟨shearIsotopy 0 F contDiff_const hF h₀ h₁, fun τ p ↦ by
    simp only [shearIsotopy, depthShift, across, Pi.zero_apply, Pi.neg_apply, neg_zero, add_zero]⟩

private theorem depth_motion {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (off : ∀ x z, z ∉ Ioo a b → F (x,z) = 0) :
    ∃ I : AmbientIsotopy, ∀ τ p, I.forward (τ,p) = (p.1, p.2.1 + τ * F (p.1,p.2.2), p.2.2) := by
  let δ := min a (1-b)
  have hδ : 0 < δ := lt_min ha (sub_pos.mpr hb)
  let d : DepthTranslation := ⟨F,hF,δ,hδ,fun x z hz ↦ off x z (fun hit ↦
    hz.elim (fun h ↦ (h.trans_le (min_le_left ..)).asymm hit.1)
      (fun h ↦ by linarith only [h, min_le_right a (1-b), hit.2]))⟩
  exact ⟨d.isotopy, fun _ _ ↦ rfl⟩

private theorem interval_images_disjoint {n : ℕ} {v : Fin n → ℝ}
    (h : Pairwise fun i j ↦ v i + 1/5 < v j ∨ v j + 1/5 < v i) :
    Pairwise fun i j ↦ Disjoint ((fun u : ℝ ↦ v i + u/5) '' Icc 0 1)
      ((fun u : ℝ ↦ v j + u/5) '' Icc 0 1) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨u,hu,rfl⟩ ⟨w,hw,eq⟩
  obtain lt | lt := h hij <;> linarith only [lt,eq,hu.1,hu.2,hw.1,hw.2]

/-- In any prescribed neighborhood of a cut, a relative ambient isotopy takes the
entire width of each horizontal braid band to its assigned vertical rectangle. -/
theorem exists_isotopy_vertical_at_cut {n : ℕ} (B : BraidStrips n)
    {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hb : b < 1)
    (slot : Equiv.Perm (Fin n)) :
    ∃ I : AmbientIsotopy, I.Collared ∧
      (∀ τ p, p.2.2 ∉ Ioo a b → I.forward (τ,p) = p) ∧
      (∀ τ p, (I.forward (τ,p)).2.2 = p.2.2) ∧
      ∀ᶠ z in 𝓝 c, ∀ i u, u ∈ Icc 0 1 →
        I.endpoint (shiftedParam i (B.horizontal i) (B.depth i) (u,z)) =
          rectangleParam (slot i) (u,z) := by
  classical
  obtain ⟨w, hw, hzero, hone⟩ := smooth_plateau isOpen_Ioo.isClosed_compl
    (isClosed_singleton (x := c)) (disjoint_singleton_right.mpr (not_not.mpr ⟨hac,hcb⟩))
  have off (z : ℝ) (hz : z ∉ Ioo a b) : w z = 0 := (hzero z hz).self_of_nhds
  have near := hone c (mem_singleton c)
  obtain ⟨k, hsep⟩ := B.exists_separating_shear ⟨(ha.trans hac).le,(hcb.trans hb).le⟩
  let X (i : Fin n) (z : ℝ) := i.val + B.horizontal i z + k * B.depth i z + 1 - 1/10
  let Y (i : Fin n) : ℝ := i.val
  let S (i : Fin n) : ℝ := (slot i).val + 1 - 1/10
  have hX (i) : ContDiff ℝ ∞ (X i) :=
    (((contDiff_const.add (B.smooth_horizontal i)).add
      (contDiff_const.mul (B.smooth_depth i))).add contDiff_const).sub contDiff_const
  have disjX : Pairwise fun i j ↦
      Disjoint ((fun u : ℝ ↦ X i c + u/5) '' Icc 0 1) ((fun u : ℝ ↦ X j c + u/5) '' Icc 0 1) := by
    apply interval_images_disjoint
    intro i j hij
    obtain lt | lt := hsep hij
    · left; dsimp [X]; linarith only [lt]
    · right; dsimp [X]; linarith only [lt]
  obtain ⟨d, hd, ed⟩ := exists_offset c (fun i p ↦ X i p.1 + p.2/5)
    (fun i ↦ ((hX i).continuous.comp continuous_fst).add (continuous_snd.div_const 5))
    disjX (fun i z ↦ Y i - B.depth i z) (fun i ↦ contDiff_const.sub (B.smooth_depth i))
  have disjY : Pairwise fun i j ↦ Disjoint ((fun _ : ℝ ↦ Y i) '' Icc (0:ℝ) 1)
      ((fun _ : ℝ ↦ Y j) '' Icc (0:ℝ) 1) := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨_,_,rfl⟩ ⟨_,_,eq⟩
    exact hij (Fin.ext (Nat.cast_injective (R := ℝ) eq.symm))
  obtain ⟨x, hx, ex⟩ := exists_offset c (fun i _ ↦ Y i) (fun _ ↦ continuous_const)
    disjY (fun i z ↦ S i - X i z) (fun i ↦ contDiff_const.sub (hX i))
  have disjS : Pairwise fun i j ↦ Disjoint ((fun u : ℝ ↦ S i + u/5) '' Icc 0 1)
      ((fun u : ℝ ↦ S j + u/5) '' Icc 0 1) := by
    apply interval_images_disjoint
    intro i j hij
    have ne : (slot i).val ≠ (slot j).val := fun eq ↦ hij (slot.injective (Fin.ext eq))
    obtain lt | lt := lt_or_gt_of_ne ne
    · left
      have hn : ((slot i).val : ℝ) + 1 ≤ (slot j).val := by exact_mod_cast lt
      dsimp [S]; linarith
    · right
      have hn : ((slot j).val : ℝ) + 1 ≤ (slot i).val := by exact_mod_cast lt
      dsimp [S]; linarith
  obtain ⟨e, he, ee⟩ := exists_offset c (fun i p ↦ S i + p.2/5)
    (fun _ ↦ continuous_const.add (continuous_snd.div_const _)) disjS (fun i _ ↦ -Y i)
    (fun _ ↦ contDiff_const)
  have horiz (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :=
    horizontal_motion (fun p ↦ w p.2 * v p) ((hw.comp contDiff_snd).mul hv)
      (fun y ↦ by rw [off 0 (fun h ↦ ha.asymm h.1),zero_mul])
      (fun y ↦ by rw [off 1 (fun h ↦ hb.asymm h.2),zero_mul])
  have vert (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ ∞ v) :=
    depth_motion ha hb (fun p ↦ w p.2 * v p) ((hw.comp contDiff_snd).mul hv)
      (fun _ z hz ↦ by rw [off z hz,zero_mul])
  obtain ⟨I₁,H₁⟩ := horiz (fun p ↦ k*p.1) (contDiff_const.mul contDiff_fst)
  obtain ⟨I₂,H₂⟩ := vert d hd
  obtain ⟨I₃,H₃⟩ := horiz x hx
  obtain ⟨I₄,H₄⟩ := vert e he
  let I := ((I₁.trans I₂).trans I₃).trans I₄
  have fixed (τ) (p : Space) (hp : p.2.2 ∉ Ioo a b) : I.forward (τ,p) = p := by
    change I₄.forward (τ, I₃.forward (τ, I₂.forward (τ, I₁.forward (τ,p)))) = p
    simp only [H₁,H₂,H₃,H₄,off _ hp,zero_mul,mul_zero,add_zero]
  refine ⟨I, ⟨min a (1-b), lt_min ha (sub_pos.mpr hb), fun p h ↦ fixed 1 p ?_⟩,
    fixed, ?_, ?_⟩
  · intro hit
    rcases h with lo | hi
    · exact (lo.trans_le (min_le_left ..)).asymm hit.1
    · linarith only [hi, min_le_right a (1-b), hit.2]
  · intro τ p
    change (I₄.forward (τ, I₃.forward (τ, I₂.forward (τ, I₁.forward (τ,p))))).2.2 = _
    rw [H₄,H₃,H₂,H₁]
  · filter_upwards [near, ed, ex, ee] with z hwz hd' hx' he'
    intro i u hu
    rw [shiftedParam_apply, rectangleParam_apply]
    change I₄.forward (1, I₃.forward (1, I₂.forward (1, I₁.forward (1,_)))) = _
    rw [H₁]
    simp only [hwz,one_mul]
    have first : (i.val : ℝ)+1-1/10+u/5+B.horizontal i z+k*B.depth i z = X i z + u/5 := by
      dsimp [X]; ring
    rw [first,H₂]
    simp only [hwz,one_mul,hd' i u hu,add_sub_cancel]
    rw [H₃]
    simp only [hwz,one_mul,hx' i u hu]
    rw [show X i z + u/5 + (S i-X i z) = S i + u/5 by ring,H₄]
    simp only [hwz,one_mul,he' i u hu,add_neg_cancel,S]

end

end Turaev94.RibbonGraphs.BraidStrips
