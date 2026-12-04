/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponContraction
public import Turaev94.RibbonGraphs.Completeness.CenterHeights

/-!
# Moving coupon centers by a smooth ambient perturbation

Apply an inverse contraction about a moving center and a contraction about a nearby
center. On the common inner neighborhood their composite is a translation. Outside
the two balls it fixes every point. This realizes independent small height perturbations
of finitely many centers while carrying all ribbons in the support of the motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponFrame

open Set Filter StandardProjection
open scoped ContDiff Topology

noncomputable section

private theorem exists_half_contraction {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    ∃ f g : FrameSpace → FrameSpace, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      (∀ v, ‖v‖ ≤ r/2 → f v = (1/2 : ℝ) • v) ∧
      (∀ v, r ≤ ‖v‖ → f v = v) ∧ ∀ v, r ≤ ‖v‖ → g v = v := by
  let c := coordinates (0,0,1/2)
  obtain ⟨J, _, gf, fg, inner, outer⟩ := exists_isotopy_contract_ball c hr
    (show r < (1/2 : ℝ) ∧ (1/2 : ℝ) < 1-r from ⟨hr', by linarith only [hr']⟩)
    (show (1/2 : ℝ) ∈ Ioc 0 1 by norm_num)
  let atCenter (F : Space → Space) (v : FrameSpace) := coordinates (F (ambientPoint (c+v))) - c
  have sm (I : AmbientIsotopy) : ContDiff ℝ ∞ (atCenter I.endpoint) :=
    (contDiff_coordinates.comp ((I.contDiff_timeMap 1).comp
      (contDiff_ambientPoint.comp (contDiff_const.add contDiff_id)))).sub contDiff_const
  have inverse {J K : AmbientIsotopy} (h : Function.LeftInverse K.endpoint J.endpoint) :
      Function.LeftInverse (atCenter K.endpoint) (atCenter J.endpoint) := by
    intro v
    simp only [atCenter, add_sub_cancel, ambientPoint_coordinates, h _, coordinates_ambientPoint,
      add_sub_cancel_left]
  have out (v : FrameSpace) (hv : r ≤ ‖v‖) : atCenter J.endpoint v = v := by
    have h := outer 1 (ambientPoint (c+v)) (by rwa [coordinates_ambientPoint, add_sub_cancel_left])
    change coordinates (J.forward (1, _)) - c = v
    rw [h, coordinates_ambientPoint, add_sub_cancel_left]
  refine ⟨_, _, sm J, sm J.symm, inverse gf, inverse fg, ?_, out, ?_⟩
  · intro v hv
    have h := inner (ambientPoint (c+v)) (by rwa [coordinates_ambientPoint, add_sub_cancel_left])
    simp only [coordinates_ambientPoint, add_sub_cancel_left] at h
    exact congrArg (· - c) h |>.trans (add_sub_cancel_left ..)
  · intro v hv
    simpa only [out v hv] using inverse gf v

/-- A vertical displacement on a moving inner ball extends to the surrounding slab.
Both endpoints are the identity. The action on the inner ball is a translation, so it
preserves the size, direction, and attachments of a flat coupon there. -/
private theorem exists_local_translation (c d : ℝ → FrameSpace)
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (h₀ : d 0 = 0) (h₁ : d 1 = 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1/2)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, 2*r ≤ c t 2 ∧ c t 2 ≤ 1-2*r)
    (small : ∀ t, ‖d t‖ ≤ r/8) :
    ∃ J : AmbientIsotopy, J.endpoint = id ∧
      (∀ t p, ‖coordinates p - c t‖ ≤ r/8 → coordinates (J.forward (t,p)) = coordinates p + d t) ∧
      ∀ t p, 2*r ≤ ‖coordinates p - c t‖ → J.forward (t,p) = p := by
  obtain ⟨f,g,hf,hg,gf,fg,inner,out,back⟩ := exists_half_contraction hr hr'
  let F (a b : FrameSpace) (x : FrameSpace) := b + f (g (x-a) + (a-b))
  have cancel (a b x) : F b a (F a b x) = x := by
    simp only [F, add_sub_cancel_left, gf _]
    rw [show g (x-a) + (a-b) + (b-a) = g (x-a) by abel, fg, add_sub_cancel]
  have same (a x) : F a a x = x := by simp only [F, sub_self, add_zero, fg _, add_sub_cancel]
  let e t := c t + (2 : ℝ) • d t
  have shift (t : ℝ) : ‖(2 : ℝ) • d t‖ ≤ r/4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [small t]
  have outer (a b x : FrameSpace) (hx : r ≤ ‖x-a‖) (hy : r ≤ ‖x-b‖) : F a b x = x := by
    have eq : x-a+(a-b) = x-b := by abel
    simp only [F, back _ hx, eq, out _ hy, add_sub_cancel]
  have away (t x) (h : 2*r ≤ ‖x-c t‖) : r ≤ ‖x-e t‖ := by
    have bound := norm_sub_le (x-e t) (c t-e t)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (c t) (e t), show e t-c t = _ from add_sub_cancel_left ..] at bound
    linarith only [h,bound,shift t,hr]
  have outside (t x) (h : 2*r ≤ ‖x-c t‖) : F (c t) (e t) x = x ∧ F (e t) (c t) x = x :=
    ⟨outer _ _ _ (by linarith only [h,hr]) (away t x h), outer _ _ _ (away t x h) (by linarith only [h,hr])⟩
  let act (a b : ℝ → FrameSpace) (p : ℝ × Space) := ambientPoint (F (a p.1) (b p.1) (coordinates p.2))
  have he : ContDiff ℝ ∞ e := hc.add (hd.const_smul (2 : ℝ))
  have sm (a b : ℝ → FrameSpace) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ (act a b) := by
    unfold act F
    exact contDiff_ambientPoint.comp ((hb.comp contDiff_fst).add (hf.comp
      ((hg.comp ((contDiff_coordinates.comp contDiff_snd).sub (ha.comp contDiff_fst))).add
        ((ha.comp contDiff_fst).sub (hb.comp contDiff_fst)))))
  have inv (a b : ℝ → FrameSpace) (t p) : act b a (t,act a b (t,p)) = p := by
    simp only [act, coordinates_ambientPoint, cancel, ambientPoint_coordinates]
  have fixed {t : ℝ} {p : Space} (h : 2*r ≤ ‖coordinates p-c t‖) :
      act c e (t,p) = p ∧ act e c (t,p) = p :=
    ⟨congrArg ambientPoint (outside t _ h).1, congrArg ambientPoint (outside t _ h).2⟩
  have far {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : Space) (hp : p.2.2 ≤ 0 ∨ 1 ≤ p.2.2) :
      2*r ≤ ‖coordinates p-c t‖ := by
    have h := abs_le.mp (show |p.2.2-c t 2| ≤ ‖coordinates p-c t‖ from PiLp.norm_apply_le (coordinates p-c t) 2)
    rcases hp with h₀ | h₁
    · linarith only [h.1,(inside t ht).1,h₀]
    · linarith only [h.2,(inside t ht).2,h₁]
  have maps {A B : ℝ × Space → Space} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (inv : ∀ p, B (t,A (t,p)) = p) (fix : ∀ p, 2*r ≤ ‖coordinates p-c t‖ → B (t,p) = p) :
      MapsTo (fun p ↦ A (t,p)) slab slab := by
    intro p hp
    by_contra fail
    have o : (A (t,p)).2.2 ≤ 0 ∨ 1 ≤ (A (t,p)).2.2 := by
      change ¬ (0 ≤ _ ∧ _ ≤ 1) at fail
      exact (not_and_or.mp fail).imp le_of_not_ge le_of_not_ge
    change ¬ A (t,p) ∈ slab at fail
    exact fail (Set.mem_of_eq_of_mem ((fix _ (far ht _ o)).symm.trans (inv p)) hp)
  have ends t (h : d t = 0) (p : Space) : act c e (t,p) = p := by
    simp only [act,e,h,smul_zero,add_zero,same,ambientPoint_coordinates]
  let J : AmbientIsotopy := {
    forward := act c e
    backward := act e c
    smooth := sm _ _ hc he
    smooth_inv := sm _ _ he hc
    maps_slab := fun t ht ↦ maps ht (inv c e t) (fun _ h ↦ (fixed h).2)
    inv_maps_slab := fun t ht ↦ maps ht (inv e c t) (fun _ h ↦ (fixed h).1)
    left_inv := fun t _ p _ ↦ inv c e t p
    right_inv := fun t _ p _ ↦ inv e c t p
    start := fun p _ ↦ ends 0 h₀ p
    fixed := fun t ht p hp ↦ (fixed (far ht p (hp.imp Eq.le Eq.ge))).1 }
  refine ⟨J,funext (ends 1 h₁), ?_, fun _ _ h ↦ (fixed h).1⟩
  intro t p hp
  let v := coordinates p-c t
  have norm2 (x : FrameSpace) : ‖(2 : ℝ) • x‖ = 2*‖x‖ := by simp [norm_smul]
  have hv : ‖(2 : ℝ) • v‖ ≤ r/4 := by rw [norm2]; linarith only [hp]
  have double := inner ((2 : ℝ) • v) (hv.trans (by linarith only [hr]))
  rw [smul_smul, show (1/2 : ℝ)*2=1 by norm_num, one_smul] at double
  have eq : c t-e t = -((2 : ℝ) • d t) := by simp [e]
  have h := norm_sub_le ((2 : ℝ) • v) ((2 : ℝ) • d t)
  have room : ‖(2 : ℝ) • v - (2 : ℝ) • d t‖ ≤ r/2 := by linarith only [hv,h,shift t]
  change coordinates (ambientPoint (e t+f (g v+(c t-e t)))) = _
  rw [coordinates_ambientPoint, ← double, gf, eq, ← sub_eq_add_neg, inner _ room]
  dsimp only [e,v]
  module

private theorem uniform_lower_bound {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ)
    (cont : ∀ i, Continuous (f i)) (pos : ∀ i t, t ∈ Icc (0 : ℝ) 1 → 0 < f i t) :
    ∃ a > (0 : ℝ), ∀ i t, t ∈ Icc (0 : ℝ) 1 → a ≤ f i t := by
  let S := ⋃ i, f i '' Icc (0 : ℝ) 1
  have compact : IsCompact S := isCompact_iUnion fun i ↦ isCompact_Icc.image (cont i)
  obtain ⟨a,ha,lower⟩ := compact.exists_forall_le' continuous_id.continuousOn (a := 0)
    (by intro x hx; obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hx; exact pos i t ht)
  exact ⟨a,ha,fun i t ht ↦ lower _ (mem_iUnion.mpr ⟨i,t,ht,rfl⟩)⟩

private theorem exists_center_radius {n : ℕ} (c : Fin n → ℝ → FrameSpace)
    (hc : ∀ i, Continuous (c i))
    (apart : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fun i ↦ c i t))
    (inside : ∀ i t, t ∈ Icc (0 : ℝ) 1 → c i t 2 ∈ Ioo (0 : ℝ) 1) :
    ∃ r ∈ Ioo (0 : ℝ) (1/2), (∀ i t, t ∈ Icc (0 : ℝ) 1 → 2*r ≤ c i t 2 ∧ c i t 2 ≤ 1-2*r) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → 4*r ≤ dist (c i t) (c j t) := by
  have cz (i) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hc i)
  obtain ⟨a,ha,wall⟩ := uniform_lower_bound (fun i t ↦ min (c i t 2) (1-c i t 2))
    (fun i ↦ (cz i).min (continuous_const.sub (cz i)))
    (fun i t h ↦ lt_min (inside i t h).1 (sub_pos.mpr (inside i t h).2))
  let P := {p : Fin n × Fin n // p.1 ≠ p.2}
  obtain ⟨b,hb,sep⟩ := uniform_lower_bound (fun (p : P) t ↦ dist (c p.val.1 t) (c p.val.2 t))
    (fun p ↦ (hc _).dist (hc _)) (fun p t ht ↦ dist_pos.mpr (fun e ↦ p.property (apart t ht e)))
  let r := min (1/4) (min (a/2) (b/4))
  have ra : r ≤ a/2 := (min_le_right ..).trans (min_le_left ..)
  have rb : r ≤ b/4 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
    (min_le_left ..).trans_lt (by norm_num)⟩, ?_, ?_⟩
  · intro i t ht
    have lo := (wall i t ht).trans (min_le_left ..)
    have hi := (wall i t ht).trans (min_le_right ..)
    exact ⟨by linarith only [lo,ra], by linarith only [hi,ra]⟩
  · intro t ht i j hij
    exact (show 4*r ≤ b by linarith only [rb]).trans (sep ⟨(i,j),hij⟩ t ht)

private theorem compose_translations {n : ℕ} (c d : Fin n → ℝ → FrameSpace)
    {r : ℝ} (hr : 0 < r) (apart : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → 4*r ≤ dist (c i t) (c j t))
    (small : ∀ i t, ‖d i t‖ ≤ r/8) (J : Fin n → AmbientIsotopy) (ends : ∀ i, (J i).endpoint = id)
    (inner : ∀ i t p, ‖coordinates p-c i t‖ ≤ r/8 → coordinates ((J i).forward (t,p)) = coordinates p + d i t)
    (outer : ∀ i t p, 2*r ≤ ‖coordinates p-c i t‖ → (J i).forward (t,p) = p) (S : Finset (Fin n)) :
    ∃ K : AmbientIsotopy, K.endpoint = id ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ S, ∀ p, ‖coordinates p-c i t‖ ≤ r/8 →
        coordinates (K.forward (t,p)) = coordinates p + d i t) ∧
      ∀ t p, (∀ i ∈ S, 2*r ≤ ‖coordinates p-c i t‖) → K.forward (t,p) = p := by
  have far {t} (ht : t ∈ Icc (0 : ℝ) 1) {i j} (hij : i ≠ j) {x : FrameSpace}
      (h : ‖x-c i t‖ ≤ r/4) : 2*r ≤ ‖x-c j t‖ := by
    have H := dist_triangle (c i t) x (c j t)
    rw [dist_comm (c i t) x, dist_eq_norm x (c i t), dist_eq_norm x (c j t)] at H
    linarith only [apart t ht i j hij,H,h,hr]
  induction S using Finset.induction_on with
  | empty => exact ⟨.refl,rfl,by simp,fun _ _ _ ↦ rfl⟩
  | insert i S hi ih =>
    obtain ⟨K,hK,hinner,houter⟩ := ih
    refine ⟨K.trans (J i), funext (fun p ↦ (congrFun (ends i) (K.endpoint p)).trans (congrFun hK p)), ?_, ?_⟩
    · intro t ht j hj p hp
      change coordinates ((J i).forward (t,K.forward (t,p))) = _
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [houter t p (fun k hk ↦ far ht (i := j) (j := k) (fun e ↦ hi (e.symm ▸ hk))
          (by linarith only [hp,hr]))]
        exact inner j t p hp
      · have eq := hinner t ht j hj p hp
        have hh : ‖coordinates (K.forward (t,p))-c j t‖ ≤ r/4 := by
          rw [eq, add_sub_right_comm]
          exact (norm_add_le ..).trans (by linarith only [hp,small j t])
        rw [outer i t _ (far ht (i := j) (j := i) (fun e ↦ hi (e ▸ hj)) hh),eq]
    · intro t p hp
      change (J i).forward (t,K.forward (t,p)) = p
      rw [houter t p (fun k hk ↦ hp k (Finset.mem_insert_of_mem hk))]
      exact outer i t p (hp i (Finset.mem_insert_self ..))

/-- An endpoint-preserving ambient perturbation makes the height exchanges of disjoint
smoothly tracked centers simple and distinct in time. On an entire uniform neighborhood
of each center it acts by vertical translation. Its support stays in disjoint moving balls. -/
theorem exists_isotopy_simple_center_exchanges {n : ℕ} (c : Fin n → ℝ → FrameSpace)
    (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (apart : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fun i ↦ c i t))
    (inside : ∀ i t, t ∈ Icc (0 : ℝ) 1 → c i t 2 ∈ Ioo (0 : ℝ) 1)
    (h₀ : Function.Injective (fun i ↦ c i 0 2)) (h₁ : Function.Injective (fun i ↦ c i 1 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : AmbientIsotopy) (r : ℝ) (a : Fin n → ℝ) (B : Finset ℝ), J.endpoint = id ∧ 0 < r ∧
      (∀ i, |a i| < ε) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i p, ‖coordinates p-c i t‖ ≤ r/8 →
        coordinates (J.forward (t,p)) = coordinates p + (a i * centerTimeWeight t) • coordinateAxis 2) ∧
      (∀ t p, (∀ i, 2*r ≤ ‖coordinates p-c i t‖) → J.forward (t,p) = p) ∧
      let z i t := (J.forward (t,ambientPoint (c i t))).2.2
      (∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦ z i t)) ∧
      ∀ t ∈ B, t ∈ Ioo (0 : ℝ) 1 ∧ ∃ p : Fin n × Fin n,
        p.1 < p.2 ∧ z p.1 t = z p.2 t ∧ deriv (z p.1) t ≠ deriv (z p.2) t ∧
          ∀ q : Fin n × Fin n, q.1 < q.2 → z q.1 t = z q.2 t → q = p := by
  obtain ⟨r,hr,wall,sep⟩ := exists_center_radius c (fun i ↦ (hc i).continuous) apart inside
  let h i (t : ℝ) := c i t 2
  have smooth i : ContDiff ℝ ∞ (h i) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hc i)
  obtain ⟨a,B,small,mem,cross⟩ := exists_simple_center_exchanges h smooth h₀ h₁
    (lt_min hε (by linarith only [hr.1] : 0 < r/8))
  let d i t := (a i * centerTimeWeight t) • coordinateAxis 2
  have bound i t : ‖d i t‖ ≤ r/8 := by
    have ax : ‖coordinateAxis 2‖ = 1 := by simp [coordinateAxis]
    change ‖(_ : ℝ) • _‖ ≤ _
    rw [norm_smul,ax,mul_one,Real.norm_eq_abs,abs_mul]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (abs_centerTimeWeight_le_one t)).trans_lt
      ((small i).trans_le (min_le_right ..))).le
  have sm i : ContDiff ℝ ∞ (d i) := (contDiff_const.mul contDiff_centerTimeWeight).smul contDiff_const
  have endpoint i {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : d i t = 0 := by
    simp only [d,centerTimeWeight_eq_zero ht,mul_zero,zero_smul]
  choose J endJ inner outer using (fun i ↦ exists_local_translation (c i) (d i) (hc i) (sm i)
    (endpoint i (by simp)) (endpoint i (by simp)) hr.1 hr.2 (wall i) (bound i))
  obtain ⟨K,ends,Kinner,Kouter⟩ := compose_translations c d hr.1 sep bound J endJ inner outer Finset.univ
  let z i (t : ℝ) := (K.forward (t,ambientPoint (c i t))).2.2
  have eq i : EqOn (z i) (shiftedHeight (h i) (a i)) (Icc 0 1) := by
    intro t ht
    have e := Kinner t ht i (Finset.mem_univ _) (ambientPoint (c i t))
      (by rw [coordinates_ambientPoint,sub_self,norm_zero]; linarith only [hr.1])
    rw [coordinates_ambientPoint] at e
    have v := congrArg (fun x : FrameSpace ↦ x 2) e
    simpa [z,coordinates,d,coordinateAxis,h,shiftedHeight] using v
  refine ⟨K,r,a,B,ends,hr.1,fun i ↦ (small i).trans_le (min_le_left ..),
    fun t ht i ↦ Kinner t ht i (Finset.mem_univ _), fun t p hp ↦ Kouter t p (fun i _ ↦ hp i), ?_, ?_⟩
  · intro t
    rw [mem t]
    apply and_congr_right
    intro ht
    change (¬ Function.Injective _) ↔ ¬ Function.Injective (fun i ↦ z i t)
    rw [show (fun i ↦ z i t) = _ from funext (fun i ↦ eq i ht)]
  · intro t ht
    obtain ⟨it, p, lt,e,ne,uniq⟩ := cross t ht
    have dz i : deriv (z i) t = deriv (shiftedHeight (h i) (a i)) t :=
      Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Icc_mem_nhds it.1 it.2) (eq i))
    have ht' := Ioo_subset_Icc_self it
    refine ⟨it,p,lt,(eq _ ht').trans (e.trans (eq _ ht').symm), ?_, ?_⟩
    · change deriv (z _) t ≠ deriv (z _) t
      rw [dz,dz]
      exact ne
    · intro q lt eqz
      exact uniq q lt ((eq _ ht').symm.trans (eqz.trans (eq _ ht')))

end

end Turaev94.RibbonGraphs.CouponFrame
