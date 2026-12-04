/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponContraction
import Turaev94.RibbonGraphs.Completeness.CenterMotion
import Turaev94.RibbonGraphs.Completeness.RegularTimes
import Turaev94.RibbonGraphs.Completeness.CouponLocalization
import Turaev94.RibbonGraphs.Completeness.CouponFlattening
import Turaev94.RibbonGraphs.Completeness.MatchingCharts
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
public import Mathlib.Data.Set.Card

/-!
# Sampling the coupon centers in an isotopy of sliced diagrams

Track the physical midpoint of each source coupon as a material point. The terminal
matching places it on the corresponding target coupon. The two endpoint slicings
therefore separate these heights even if the endpoint map reparametrizes a coupon.

An ambient perturbation gives a finite set of simple, single-pair height coincidences.
The partition separates those times, and one positive height gap works simultaneously
at every sample time, also for movies with fewer than two coupons.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open Set CategoryTheory CouponFrame
open scoped ContDiff

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
variable {D : StandardProjection G} {E : StandardProjection H}

private theorem center_mem (D : StandardProjection G) (i : Fin G.surface.coupons) :
    ambientPoint (D.frame i).center ∈ (G.surface.coupon i).support := by
  rw [(D.flat i).1]
  let F := D.frame i
  have mid {a b : ℝ} (h : a < b) : (a+b)/2 ∈ Icc a b :=
    ⟨by linarith only [h], by linarith only [h]⟩
  exact ⟨⟨mid F.width_pos,mid F.height_pos⟩,rfl⟩

private theorem coupon_height_mem (D : StandardProjection G) (i : Fin G.surface.coupons)
    {p : Space} (hp : p ∈ (G.surface.coupon i).support) :
    p.2.2 ∈ Icc ((Event.coupon i).lower D) ((Event.coupon i).upper D) := by
  rw [(D.flat i).1] at hp
  exact hp.1.2

private theorem exists_sample_gap {n N : ℕ} {w : Fin n → ℝ → ℝ} (τ : Fin (N+1) → ℝ)
    (inj : ∀ j, Function.Injective (fun i ↦ w i (τ j))) :
    ∃ δ > (0 : ℝ), ∀ j i k, i ≠ k → δ ≤ |w i (τ j) - w k (τ j)| := by
  let A := Fin (N+1) × {p : Fin n × Fin n // p.1 ≠ p.2}
  let f (x : A) := |w x.2.val.1 (τ x.1) - w x.2.val.2 (τ x.1)|
  obtain ⟨δ,pos,lower⟩ := (Set.finite_range f).isCompact.exists_forall_le' continuous_id.continuousOn
    (a := (0 : ℝ)) (by rintro _ ⟨x,rfl⟩; exact abs_pos.mpr (sub_ne_zero.mpr (fun e ↦ x.2.property (inj x.1 e))))
  exact ⟨δ,pos,fun j i k h ↦ lower _ ⟨(j,⟨(i,k),h⟩),rfl⟩⟩

/-- Relative orders at the endpoints of two adjacent samples in a center movie. -/
private theorem center_orders_across_interval {n : ℕ} (w : Fin n → ℝ → ℝ)
    (smooth : ∀ i, Differentiable ℝ (w i)) {B : Finset ℝ} {a b : ℝ}
    (ha : a ∉ B) (hb : b ∉ B) (lower : 0 ≤ a) (upper : b ≤ 1) (lt : a < b)
    (bad : ∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦ w i t))
    (simple : ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1 ∧ ∃ p : Fin n × Fin n,
      p.1 < p.2 ∧ w p.1 t = w p.2 t ∧ deriv (w p.1) t ≠ deriv (w p.2) t ∧
      ∀ q : Fin n × Fin n, q.1 < q.2 → w q.1 t = w q.2 t → q = p)
    (count : (Ioo a b ∩ (B : Set ℝ)).ncard ≤ 1) :
    (∀ i j, w i a < w j a ↔ w i b < w j b) ∨
      ∃ p : Fin n × Fin n, p.1 < p.2 ∧ (w p.1 a < w p.2 a ↔ w p.2 b < w p.1 b) ∧
        ∀ i j, i < j → (i,j) ≠ p → (w i a < w j a ↔ w i b < w j b) := by
  classical
  have meet {i j : Fin n} (hne : i ≠ j) {t : ℝ} (ht : t ∈ Icc a b) (eq : w i t = w j t) :
      t ∈ Ioo a b ∩ (B : Set ℝ) := by
    have mem := (bad t).mpr ⟨⟨lower.trans ht.1, ht.2.trans upper⟩, fun inj ↦ hne (inj eq)⟩
    exact ⟨⟨lt_of_le_of_ne ht.1 (fun e ↦ ha (e ▸ mem)), lt_of_le_of_ne ht.2 (fun e ↦ hb (e ▸ mem))⟩,mem⟩
  by_cases nonempty : (Ioo a b ∩ (B : Set ℝ)).Nonempty
  swap
  · left
    intro i j
    by_cases eq : i = j
    · simp [eq]
    · exact height_order_iff_of_no_coincidence (smooth i).continuous (smooth j).continuous lt.le
        (fun t ht eqw ↦ nonempty ⟨t,meet eq ht eqw⟩)
  have pos := (Set.ncard_pos (B.finite_toSet.inter_of_right _)).mpr nonempty
  obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp (le_antisymm count pos)
  have mem : c ∈ Ioo a b ∩ (B : Set ℝ) := hc ▸ Set.mem_singleton c
  obtain ⟨_,p,plt,atc,diff,uniq⟩ := simple c mem.2
  have only {t} (h : t ∈ Ioo a b ∩ (B : Set ℝ)) : t = c := Set.mem_singleton_iff.mp (hc ▸ h)
  refine Or.inr ⟨p,plt,height_order_reversed_of_simple_coincidence (smooth _) (smooth _) mem.1 atc diff
    (fun _ ht eq ↦ only (meet plt.ne ht eq)), ?_⟩
  intro i j hij hp
  apply height_order_iff_of_no_coincidence (smooth i).continuous (smooth j).continuous lt.le
  intro t ht eq
  obtain rfl := only (meet hij.ne ht eq)
  exact hp (uniq _ hij eq)

/-- Separate coupon height coincidences and any additional finite set of
interior times with a common partition. Each open subinterval contains at
most one marked time, and each sample retains a uniform gap between distinct centers. -/
theorem exists_joint_regular_times {n : ℕ} (w : Fin n → ℝ → ℝ)
    (smooth : ∀ i, Differentiable ℝ (w i)) (B extra : Finset ℝ)
    (inside : ∀ t ∈ extra, t ∈ Ioo (0 : ℝ) 1)
    (bad : ∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦ w i t))
    (simple : ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1 ∧ ∃ p : Fin n × Fin n,
      p.1 < p.2 ∧ w p.1 t = w p.2 t ∧ deriv (w p.1) t ≠ deriv (w p.2) t ∧
      ∀ q : Fin n × Fin n, q.1 < q.2 → w q.1 t = w q.2 t → q = p) :
    ∃ (N : ℕ) (τ : Fin (N+1) → ℝ), StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧
      (∀ j, τ j ∉ B ∪ extra) ∧
      (∀ j : Fin N, (Ioo (τ j.castSucc) (τ j.succ) ∩ ((B ∪ extra : Finset ℝ) : Set ℝ)).ncard =
        if (B ∪ extra).Nonempty then 1 else 0) ∧
      (∀ j : Fin N, let a := τ j.castSucc; let b := τ j.succ
        (∀ i k, w i a < w k a ↔ w i b < w k b) ∨
          ∃ p : Fin n × Fin n, p.1 < p.2 ∧ (w p.1 a < w p.2 a ↔ w p.2 b < w p.1 b) ∧
            ∀ i k, i < k → (i,k) ≠ p → (w i a < w k a ↔ w i b < w k b)) ∧
      ∃ δ > (0 : ℝ), ∀ j i k, i ≠ k → δ ≤ |w i (τ j) - w k (τ j)| := by
  classical
  obtain ⟨N,τ,_,mono,first,last,miss,gaps⟩ := exists_regular_time_partition (B ∪ extra)
    (fun t h ↦ (Finset.mem_union.mp h).elim (fun hb ↦ (simple t hb).1) (inside t))
  have avoid (j) : τ j ∉ B := fun h ↦ miss j (Finset.mem_union_left _ h)
  refine ⟨N,τ,mono,first,last,miss,gaps,?_,?_⟩
  · intro j
    apply center_orders_across_interval w smooth (avoid _) (avoid _) (first ▸ mono.monotone (Fin.zero_le _))
      (last ▸ mono.monotone (Fin.le_last _)) (mono j.castSucc_lt_succ) bad simple
    have sub : Ioo (τ j.castSucc) (τ j.succ) ∩ (B : Set ℝ) ⊆
        Ioo (τ j.castSucc) (τ j.succ) ∩ ((B ∪ extra : Finset ℝ) : Set ℝ) :=
      fun t ht ↦ ⟨ht.1,Finset.mem_union_left _ ht.2⟩
    exact (Set.ncard_le_ncard sub ((B ∪ extra).finite_toSet.inter_of_right _)).trans
      ((gaps j).le.trans (by split <;> decide))
  · apply exists_sample_gap (w := w) τ
    intro j
    by_contra hj
    exact avoid j ((bad _).mpr ⟨⟨first ▸ mono.monotone (Fin.zero_le j),last ▸ mono.monotone (Fin.le_last j)⟩,hj⟩)

/-- Perturb a matched ambient movie relative to both endpoints so coincidences
of the material coupon-center heights are finite, transverse, and single-pair. -/
theorem exists_simple_coupon_movie_of_realization_eq (d : D.SlicedProjection) (e : E.SlicedProjection)
    (h : d.realization = e.realization) :
    ∃ I : AmbientIsotopy, Nonempty (ColoredMatching I G H) ∧
      let w (i : Fin G.surface.coupons) (t : ℝ) := (I.forward (t,ambientPoint (D.frame i).center)).2.2
      ∃ B : Finset ℝ,
        (∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦ w i t)) ∧
        ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1 ∧ ∃ p : Fin G.surface.coupons × Fin G.surface.coupons,
          p.1 < p.2 ∧ w p.1 t = w p.2 t ∧ deriv (w p.1) t ≠ deriv (w p.2) t ∧
          ∀ q : Fin G.surface.coupons × Fin G.surface.coupons, q.1 < q.2 → w q.1 t = w q.2 t → q = p := by
  classical
  obtain ⟨I,⟨m⟩⟩ := (G.isotopyClass_eq_iff H).mp h
  let p i := ambientPoint (D.frame i).center
  let c i (t : ℝ) := coordinates (I.forward (t,p i))
  have sm i : ContDiff ℝ ∞ (c i) := contDiff_coordinates.comp (I.smooth.comp (contDiff_id.prodMk contDiff_const))
  have interior i := G.surface.coupon_interior i (center_mem D i)
  have slabp i : p i ∈ slab := Ioo_subset_Icc_self (interior i)
  have inside i t (ht : t ∈ Icc (0 : ℝ) 1) := I.height_mem_Ioo ht (interior i)
  have start : Function.Injective (fun i ↦ c i 0 2) := by
    intro i j he
    change (I.forward (0,p i)).2.2 = (I.forward (0,p j)).2.2 at he
    rw [I.start _ (slabp i), I.start _ (slabp j)] at he
    exact Event.coupon.inj (d.generic.eq_of_height_mem (e := .coupon i) (f := .coupon j) trivial trivial
      (coupon_height_mem D i (center_mem D i)) (he ▸ coupon_height_mem D j (center_mem D j)))
  have finish : Function.Injective (fun i ↦ c i 1 2) := by
    have tgt i : I.endpoint (p i) ∈ (H.surface.coupon (m.coupons i)).support := by
      obtain ⟨x,hx,ex⟩ := center_mem D i
      obtain ⟨φ,hφ,_⟩ := m.exists_coupon_reparametrization i
      exact ⟨_,(φ ⟨x,hx⟩).property, (hφ ⟨x,hx⟩).trans (congrArg I.endpoint ex)⟩
    intro i j he
    change (I.endpoint (p i)).2.2 = (I.endpoint (p j)).2.2 at he
    exact m.coupons.injective (Event.coupon.inj (e.generic.eq_of_height_mem
      (e := .coupon (m.coupons i)) (f := .coupon (m.coupons j)) trivial trivial
      (coupon_height_mem E _ (tgt i)) (he ▸ coupon_height_mem E _ (tgt j))))
  have apart t (ht : t ∈ Icc (0 : ℝ) 1) : Function.Injective (fun i ↦ c i t) := by
    intro i j he
    have he' := congrArg (fun v ↦ I.backward (t,ambientPoint v)) he
    change I.backward (t,I.forward (t,p i)) = I.backward (t,I.forward (t,p j)) at he'
    rw [I.left_inv _ ht _ (slabp i), I.left_inv _ ht _ (slabp j)] at he'
    exact start (congrArg (fun x ↦ (I.forward (0,x)).2.2) he')
  obtain ⟨J,_,_,B,endJ,_,_,_,_,bad,regular⟩ := exists_isotopy_simple_center_exchanges c sm apart inside start finish zero_lt_one
  let K := I.trans J
  have endK : K.endpoint = I.endpoint := funext (fun x ↦ congrFun endJ (I.endpoint x))
  exact ⟨K,m.nonempty_of_endpoint_eq endK,B,bad,regular⟩

/-- Equality of realizations supplies an ambient movie with discrete regular sampling
times for its coupon centers. The same matched endpoint surfaces support the given slicings. -/
theorem exists_regular_coupon_times_of_realization_eq (d : D.SlicedProjection) (e : E.SlicedProjection)
    (h : d.realization = e.realization) :
    ∃ I : AmbientIsotopy, Nonempty (ColoredMatching I G H) ∧
      let w (i : Fin G.surface.coupons) (t : ℝ) :=
        (I.forward (t, ambientPoint (D.frame i).center)).2.2
      ∃ (B : Finset ℝ) (N : ℕ) (τ : Fin (N+1) → ℝ), StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧
        (∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦ w i t)) ∧
        (∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1 ∧ ∃ p : Fin G.surface.coupons × Fin G.surface.coupons,
          p.1 < p.2 ∧ w p.1 t = w p.2 t ∧ deriv (w p.1) t ≠ deriv (w p.2) t ∧
          ∀ q : Fin G.surface.coupons × Fin G.surface.coupons, q.1 < q.2 → w q.1 t = w q.2 t → q = p) ∧
        (∀ j, τ j ∉ B) ∧
        (∀ j : Fin N, (Ioo (τ j.castSucc) (τ j.succ) ∩ (B : Set ℝ)).ncard = if B.Nonempty then 1 else 0) ∧
        (∀ j : Fin N, let a := τ j.castSucc; let b := τ j.succ
          (∀ i k, w i a < w k a ↔ w i b < w k b) ∨
            ∃ p : Fin G.surface.coupons × Fin G.surface.coupons,
              p.1 < p.2 ∧ (w p.1 a < w p.2 a ↔ w p.2 b < w p.1 b) ∧
                ∀ i k, i < k → (i,k) ≠ p → (w i a < w k a ↔ w i b < w k b)) ∧
        ∃ δ > (0 : ℝ), ∀ j i k, i ≠ k → δ ≤ |w i (τ j) - w k (τ j)| := by
  obtain ⟨K,m,B,bad,regular⟩ := exists_simple_coupon_movie_of_realization_eq d e h
  let p i := ambientPoint (D.frame i).center
  let w i (t : ℝ) := (K.forward (t,p i)).2.2
  have smooth (i) : Differentiable ℝ (w i) :=
    ((K.smooth.comp (contDiff_id.prodMk (contDiff_const (c := p i)))).snd.snd).differentiable (by decide)
  obtain ⟨N,τ,mono,first,last,samples,gaps,orders,gap⟩ :=
    exists_joint_regular_times w smooth B ∅ (by simp) bad regular
  exact ⟨K,m,B,N,τ,mono,first,last,bad,regular,
    by simpa using samples,by simpa using gaps,orders,gap⟩

end

end Turaev94.RibbonGraphs.StandardProjection
