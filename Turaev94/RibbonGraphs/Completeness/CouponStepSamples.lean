/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.SampleSlicing
public import Turaev94.RibbonGraphs.Completeness.IsotopySubdivision

/-!
# Short regular samples of a coupon movie

Auxiliary interior marks in the coupon-center partition enforce an arbitrary
time tolerance. This allows the same subdivision to isolate exchanges and to
control the material displacement and relative spatial derivative.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory Filter
open scoped Topology

/-- A time tolerance for arbitrary pairs of times on the compact material surface. -/
theorem AmbientIsotopy.exists_relative_time_tolerance (I : AmbientIsotopy) {k l : ℕ}
    (G : RibbonSurface k l) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, dist t u < δ →
      ∀ p ∈ G.support, dist (I.timeMap u p) (I.timeMap t p) < ε ∧
        ‖I.relativeDerivative t u p - ContinuousLinearMap.id ℝ Space‖ < ε := by
  let F (x : ℝ × ℝ × Space) := (I.timeMap x.1 x.2.2, I.relativeDerivative x.2.1 x.1 x.2.2)
  have cu : Continuous fun x : ℝ × ℝ × Space ↦ (x.1,x.2.2) :=
    continuous_fst.prodMk continuous_snd.snd
  have ct : Continuous fun x : ℝ × ℝ × Space ↦ (x.2.1,x.2.2) := continuous_snd
  have cont : Continuous F := (I.smooth.continuous.comp cu).prodMk
    ((I.continuous_spatial_derivative.comp cu).clm_comp
      (I.symm.continuous_spatial_derivative.comp (continuous_snd.fst.prodMk (I.smooth.continuous.comp ct))))
  have compact : IsCompact (Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ G.support)) :=
    isCompact_Icc.prod (isCompact_Icc.prod G.isCompact)
  obtain ⟨δ,hδ,near⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) ε pos
  refine ⟨δ,hδ,?_⟩
  intro t ht u hu close p hp
  have est := near (u,t,p) ⟨hu,ht,hp⟩ (t,t,p) ⟨ht,ht,hp⟩ (by rwa [dist_prod_same_right,dist_comm])
  change max (dist (I.timeMap u p) (I.timeMap t p))
    (dist (I.relativeDerivative t u p) (I.relativeDerivative t t p)) < ε at est
  rw [max_lt_iff,I.relativeDerivative_self ht (G.in_slab p hp)] at est
  exact ⟨est.1,by simpa only [dist_eq_norm] using est.2⟩

private theorem exists_interior_marks {δ : ℝ} (hδ : 0 < δ) :
    ∃ grid : Finset ℝ, (∀ x ∈ grid, x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ a b : unitInterval, δ ≤ b.val-a.val →
        ∃ x ∈ grid, ∃ y ∈ grid, a.val < x ∧ x < y ∧ y < b.val := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (3/δ)
  have pos : (0 : ℝ) < N := (div_pos (by norm_num : (0:ℝ) < 3) hδ).trans hN
  let node (i : ℕ) := (i : ℝ) / N
  let grid := (Finset.Ioo 0 N).image node
  have grid_mem {i : ℕ} (h : node i ∈ Ioo (0:ℝ) 1) : node i ∈ grid := by
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_Ioo.mpr ⟨?_,?_⟩,rfl⟩
    · exact_mod_cast (by simpa using (lt_div_iff₀ pos).mp h.1 : (0:ℝ) < i)
    · exact_mod_cast (div_lt_one pos).mp h.2
  refine ⟨grid,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hi
    exact ⟨div_pos (by exact_mod_cast lo) pos,(div_lt_one pos).mpr (by exact_mod_cast hi)⟩
  · intro a b wide
    let i := ⌊a.val*N⌋₊
    have lo : (i : ℝ) ≤ a.val*N := Nat.floor_le (mul_nonneg a.property.1 pos.le)
    have hi : a.val*N < (i : ℝ)+1 := Nat.lt_floor_add_one _
    have gap : (3:ℝ) < (b.val-a.val)*N :=
      ((div_lt_iff₀ hδ).mp hN).trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right wide pos.le)
    have x : a.val < node (i+1) := (lt_div_iff₀ pos).mpr (by push_cast; exact hi)
    have y : node (i+2) < b.val := (div_lt_iff₀ pos).mpr (by push_cast; linarith only [lo,gap])
    have xy : node (i+1) < node (i+2) := (div_lt_div_iff_of_pos_right pos).mpr (by exact_mod_cast Nat.lt_succ_self (i+1))
    exact ⟨_,grid_mem ⟨a.property.1.trans_lt x,(xy.trans y).trans_le b.property.2⟩,
      _,grid_mem ⟨(a.property.1.trans_lt x).trans xy,y.trans_le b.property.2⟩,x,xy,y⟩

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
variable {D : StandardProjection G} {E : StandardProjection H}

/-- One matched ambient movie supplies both endpoint words and arbitrarily
short steps. Each step contains at most one exceptional coupon-center time.
The derivative estimate refers to the material movie at all intermediate times. -/
theorem exists_short_sliced_coupon_samples (d : D.SlicedProjection) (e : E.SlicedProjection)
    (eq : d.realization = e.realization) {K : Set Space} (compact : IsCompact K)
    (inside : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (I : AmbientIsotopy) (B : Finset ℝ), Nonempty (ColoredMatching I G H) ∧
      (∀ x, x ∈ B ↔ x ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun q ↦
        (I.forward (x,CouponFrame.ambientPoint (D.frame q).center)).2.2)) ∧
      ∀ ε > (0 : ℝ), ∃ (N : ℕ) (τ : Fin (N+1) → unitInterval)
        (J : Fin (N+1) → AmbientIsotopy) (hc : ∀ i, (J i).Collared)
        (S : Fin (N+1) → ColoredRibbonSurface C s t) (P : ∀ i, StandardProjection (S i))
        (w : ∀ i, (P i).SlicedProjection),
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧ (∀ j, (τ j).val ∉ B) ∧
        (w 0).readWord = d.readWord ∧ (w (Fin.last N)).readWord = e.readWord ∧
        (∀ j, (w j).realization = ((J j).mapColoredSurface G (hc j)).isotopyClass) ∧
        (∀ j p, p ∈ K ∨ (∃ q, p ∈ (G.surface.coupon q).support) →
          (J j).endpoint =ᶠ[𝓝 p] fun x ↦ I.forward ((τ j).val,x)) ∧
        (let z (i : Fin G.surface.coupons) (j : Fin (N+1)) :=
          (I.timeMap (τ j).val (CouponFrame.ambientPoint (D.frame i).center)).2.2
         (∃ η > (0 : ℝ), ∀ j i k, i ≠ k → η ≤ |z i j-z k j|) ∧
         ∀ j : Fin N, (∀ i k, z i j.castSucc < z k j.castSucc ↔ z i j.succ < z k j.succ) ∨
           ∃ p : Fin G.surface.coupons × Fin G.surface.coupons, p.1 < p.2 ∧
             (z p.1 j.castSucc < z p.2 j.castSucc ↔ z p.2 j.succ < z p.1 j.succ) ∧
             ∀ i k, i < k → (i,k) ≠ p → (z i j.castSucc < z k j.castSucc ↔ z i j.succ < z k j.succ)) ∧
        ∀ j : Fin N, let lo := (τ j.castSucc).val; let hi := (τ j.succ).val
          (Ioo lo hi ∩ (B : Set ℝ)).ncard ≤ 1 ∧
          ∀ t ∈ Icc lo hi, ∀ u ∈ Icc lo hi, ∀ p ∈ G.surface.support,
            dist (I.timeMap u p) (I.timeMap t p) < ε ∧
            ‖I.relativeDerivative t u p - ContinuousLinearMap.id ℝ Space‖ < ε := by
  classical
  obtain ⟨I,B,m,bad,samples⟩ := exists_sliced_coupon_samples_of_realization_eq d e eq compact inside
  refine ⟨I,B,m,bad,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := I.exists_relative_time_tolerance G.surface hε
  obtain ⟨grid,interior,fine⟩ := exists_interior_marks hδ
  obtain ⟨N,τ,J,hc,S,P,w,mono,first,last,avoid,gaps,wd,we,cls,germ,orders⟩ := samples grid interior
  refine ⟨N,τ,J,hc,S,P,w,mono,first,last,fun j h ↦ avoid j (Finset.mem_union_left _ h),
    wd,we,cls,germ,orders,?_⟩
  intro j lo hi
  let marks := Ioo lo hi ∩ ((B ∪ grid : Finset ℝ) : Set ℝ)
  have fin : marks.Finite := (B ∪ grid).finite_toSet.inter_of_right _
  have unique : marks.ncard ≤ 1 := (gaps j).le.trans (by split <;> decide)
  refine ⟨(Set.ncard_le_ncard (fun x (hx : x ∈ Ioo lo hi ∩ (B : Set ℝ)) ↦
    (⟨hx.1,Finset.mem_union_left _ hx.2⟩ : x ∈ marks)) fin).trans unique,?_⟩
  have width : hi-lo < δ := by
    by_contra! wide
    obtain ⟨x,hx,y,hy,h1,h2,h3⟩ := fine (τ j.castSucc) (τ j.succ) wide
    exact unique.not_gt ((Set.one_lt_ncard fin).mpr ⟨x,⟨⟨h1,h2.trans h3⟩,Finset.mem_union_right _ hx⟩,
      y,⟨⟨h1.trans h2,h3⟩,Finset.mem_union_right _ hy⟩,h2.ne⟩)
  have bounds {a : ℝ} (ha : a ∈ Icc lo hi) : a ∈ Icc (0 : ℝ) 1 :=
    ⟨(τ j.castSucc).property.1.trans ha.1,ha.2.trans (τ j.succ).property.2⟩
  intro t ht u hu
  apply near t (bounds ht) u (bounds hu)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [ht.1,ht.2,hu.1,hu.2,width]

end StandardProjection

end Turaev94.RibbonGraphs
