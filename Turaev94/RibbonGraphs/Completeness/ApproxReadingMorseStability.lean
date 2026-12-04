/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ApproxReadingMorse
public import Turaev94.RibbonGraphs.Completeness.PolygonalCoreApproximation
import Turaev94.RibbonGraphs.Completeness.SweepWordsImmersion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stability at an interior Morse minimum on sufficiently fine meshes

All isolating parameter intervals can be chosen before the mesh. A quadratic
bound on knot perturbations gives uniform convergence of the rounded height
velocities. Positive curvature forces every sign change in the isolating
interval into the same corner.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RoundedMesh

open Filter Set
open scoped ContDiff Topology

/-- Height velocities of perturbed rounded polygons converge uniformly when
the knot displacement is bounded by a fixed multiple of the square of the step. -/
theorem eventually_deriv_close_of_quadratic_offsets (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℝ,
      (∀ i ≤ n+1, |w i-f ((unitMesh n).knot i)| ≤ c*(unitMesh n).step^2) →
      ∀ u ∈ Icc (0:ℝ) 1, |deriv ((unitMesh n).arc w n) u - deriv f u| < ε := by
  have step : Tendsto (fun n ↦ (unitMesh n).step) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have small : ∀ᶠ n : ℕ in atTop, 2*c*(unitMesh n).step < ε/2 := by
    apply (step.const_mul (2*c)).eventually_lt_const
    simpa only [mul_zero] using half_pos hε
  filter_upwards [eventually_inscribed_close (hf.comp contDiff_snd) (half_pos hε),small]
    with n inscribed scale w hw u hu
  let M := unitMesh n
  have e := M.norm_deriv_arc_sub_deriv_arc_le (f ∘ M.knot) w (n := n)
    ((unitMesh_last n).symm ▸ hu) hw
  have rate : 2*(c*M.step^2)/M.step = 2*c*M.step := by
    field_simp [M.step_pos.ne']
  rw [rate] at e
  have near := (inscribed 0 (by simp) u hu).2
  change |deriv (M.arc (f ∘ M.knot) n) u - deriv f u| < ε/2 at near
  exact (abs_sub_le _ (deriv (M.arc (f ∘ M.knot) n) u) _).trans_lt
    (by change |deriv (M.arc w n) u - _| ≤ 2*c*M.step at e
        linarith only [e,near,scale])

private theorem knot_mono (M : RoundedMesh) : Monotone M.knot :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast h) M.step_pos.le

/-- A compact core parameter neighborhood of a nondegenerate minimum contains
exactly one simple minimum of every sufficiently fine nonhorizontal rounding
with the stated quadratic perturbation tolerance. The neighborhood lies in
any prescribed positive radius. -/
theorem exists_morse_window_of_minimum (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (crit : deriv f a = 0)
    (curv : 0 < deriv (deriv f) a) {R : ℝ} (hR : 0 < R) :
    ∃ δ ∈ Ioo (0:ℝ) R, ∃ c > (0:ℝ), Icc (a-δ) (a+δ) ⊆ Ioo 0 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℝ,
        (∀ i ≤ n+1, |w i-f ((unitMesh n).knot i)| ≤ c/4*(unitMesh n).step^2) →
        (∀ i ≤ n, (unitMesh n).velocity w i ≠ 0) →
        ∃ x ∈ Ioo (a-δ) (a+δ), deriv ((unitMesh n).arc w n) x = 0 ∧
          0 < deriv (deriv ((unitMesh n).arc w n)) x ∧
          ∀ y ∈ Icc (a-δ) (a+δ), deriv ((unitMesh n).arc w n) y = 0 → y = x := by
  let c := deriv (deriv f) a / 4
  have hc : 0 < c := div_pos curv (by norm_num)
  have ds : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have nb := continuousAt_const.eventually_lt (ds.continuous_deriv (by decide)).continuousAt
    (show 2*c < deriv (deriv f) a by dsimp only [c]; linarith only [curv])
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp nb
  let δ := min (min r R) (min a (1-a)) / 4
  have hδ : 0 < δ := div_pos (lt_min (lt_min hr hR) (lt_min ha.1 (sub_pos.mpr ha.2))) (by norm_num)
  have bounds : 4*δ ≤ r ∧ 4*δ ≤ R ∧ 4*δ ≤ a ∧ 4*δ ≤ 1-a := by
    simp only [δ,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact ⟨(min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..),
      (min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..)⟩
  have curvature (u : ℝ) (hu : u ∈ Icc (a-2*δ) (a+2*δ)) : 2*c ≤ deriv (deriv f) u := by
    apply (ball (y := u) ?_).le
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hu.1,hu.2,bounds.1,hδ]
  have inner : Icc (a-δ) (a+δ) ⊆ Ioo 0 1 := fun u hu ↦ by
    constructor <;> linarith only [hu.1,hu.2,bounds.2.2.1,bounds.2.2.2,hδ]
  let K := Icc (a-2*δ) (a+2*δ)
  have growth := (convex_Icc (a-2*δ) (a+2*δ)).mul_sub_le_image_sub_of_le_deriv
    ds.continuous.continuousOn (ds.differentiable (by decide)).differentiableOn
    (fun u hu ↦ curvature u (interior_subset hu))
  have ak : a ∈ K := ⟨by linarith only [hδ],by linarith only [hδ]⟩
  have l := growth (a-δ) ⟨by linarith only [hδ],by linarith only [hδ]⟩ a ak (by linarith only [hδ])
  have r' := growth a ak (a+δ) ⟨by linarith only [hδ],by linarith only [hδ]⟩ (by linarith only [hδ])
  rw [crit] at l r'
  have tol := mul_pos hc hδ
  refine ⟨δ,⟨hδ,by linarith only [bounds.2.1,hδ]⟩,c,hc,inner,?_⟩
  have fine := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hδ)
  filter_upwards [fine,eventually_deriv_close_of_quadratic_offsets f hf (c/4) tol]
    with n fine approx w hw reg
  let M := unitMesh n
  let d := deriv (M.arc w n)
  change M.step < δ/2 at fine
  have ab : a-δ ≤ a+δ := by linarith only [hδ]
  have el := abs_lt.mp (approx w hw (a-δ) (Ioo_subset_Icc_self (inner (left_mem_Icc.mpr ab))))
  have er := abs_lt.mp (approx w hw (a+δ) (Ioo_subset_Icc_self (inner (right_mem_Icc.mpr ab))))
  have neg : d (a-δ) < 0 := by dsimp only [d,M]; linarith only [el.2,l,tol]
  have pos : 0 < d (a+δ) := by dsimp only [d,M]; linarith only [er.1,r',tol]
  obtain ⟨x,hx,zx⟩ := intermediate_value_Icc ab ((M.contDiff_arc w n).continuous_deriv (by decide)).continuousOn
    (show 0 ∈ Icc (d (a-δ)) (d (a+δ)) from ⟨neg.le,pos.le⟩)
  have loc : x ∈ Ioo (a-δ) (a+δ) :=
    ⟨hx.1.lt_of_ne (fun eq ↦ neg.ne (eq ▸ zx)),hx.2.lt_of_ne (fun eq ↦ pos.ne' (eq ▸ zx))⟩
  let J := Icc (a-δ) (a+δ)
  let near (i : ℕ) := ∃ y ∈ J, y ∈ Ioo (M.knot (i+1)-M.radius) (M.knot (i+1)+M.radius)
  have increments {i j : ℕ} (left : near i) (right : near j) (jn : j < n)
      {k : ℕ} (ik : i ≤ k) (kj : k ≤ j) : M.velocity w k < M.velocity w (k+1) := by
    obtain ⟨p,hp,wp⟩ := left
    obtain ⟨q,hq,wq⟩ := right
    have lo := M.knot_mono ik
    have high := M.knot_mono (Nat.succ_le_succ kj)
    rw [M.knot_succ i] at wp
    have window (u : ℝ) (hu : u ∈ Icc (M.knot k) (M.knot (k+2))) : u ∈ K := by
      rw [M.knot_succ (k+1)] at hu
      constructor <;> linarith only [lo,high,hp.1,hq.2,wp.2,wq.1,hu.1,hu.2,M.separated,fine]
    have est := M.le_velocity_sub_of_morse_window f hf w (i := k)
      (fun u hu ↦ curvature u (window u hu)) (fun v hv ↦ hw v (by
        have := (Finset.mem_Icc.mp hv).2
        omega))
    exact sub_pos.mp ((mul_pos hc M.step_pos).trans_le est)
  obtain ⟨i,hin,win,flip⟩ := M.exists_window_of_critical w n reg zx
  have ni : near i := ⟨x,hx,win⟩
  have up := increments ni ni hin le_rfl le_rfl
  have unique_index {i j : ℕ} (li : near i) (rj : near j) (jn : j < n) (ij : i < j)
      (fi : M.velocity w i * M.velocity w (i+1) < 0)
      (fj : M.velocity w j * M.velocity w (j+1) < 0) : False := by
    have inc := fun k (ik : i ≤ k) (kj : k ≤ j) ↦ increments li rj jn ik kj
    have vp : 0 < M.velocity w (i+1) := by
      rcases mul_neg_iff.mp fi with h | h
      · linarith only [inc i le_rfl ij.le,h.1,h.2]
      · exact h.2
    have grow {k : ℕ} (hk : i+1 ≤ k) (kj : k ≤ j) : 0 < M.velocity w k := by
      induction k, hk using Nat.le_induction with
      | base => exact vp
      | succ k h ih => exact (ih (by omega)).trans (inc k (by omega) (by omega))
    have vj := grow ij le_rfl
    exact (mul_pos vj (vj.trans (inc j ij.le le_rfl))).asymm fj
  obtain ⟨u,_,zu,cu,uniq⟩ := M.exists_unique_extremum_on_window w hin flip
  obtain rfl := uniq x (Ioo_subset_Icc_self win) zx
  refine ⟨x,loc,zu,pos_of_mul_pos_left cu (sub_nonneg.mpr up.le),?_⟩
  intro y hy zy
  obtain ⟨j,hjn,wj,fj⟩ := M.exists_window_of_critical w n reg zy
  have nj : near j := ⟨y,hy,wj⟩
  obtain h | eq | h := lt_trichotomy i j
  · exact (unique_index ni nj hjn h flip fj).elim
  · exact uniq y (eq ▸ Ioo_subset_Icc_self wj) zy
  · exact (unique_index nj ni hin h fj flip).elim

/-- Negative curvature gives a simple maximum in a fixed isolating interval
with the same quadratic perturbation allowance. -/
theorem exists_morse_window_of_maximum (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (crit : deriv f a = 0)
    (curv : deriv (deriv f) a < 0) {R : ℝ} (hR : 0 < R) :
    ∃ δ ∈ Ioo (0:ℝ) R, ∃ c > (0:ℝ), Icc (a-δ) (a+δ) ⊆ Ioo 0 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℝ,
        (∀ i ≤ n+1, |w i-f ((unitMesh n).knot i)| ≤ c/4*(unitMesh n).step^2) →
        (∀ i ≤ n, (unitMesh n).velocity w i ≠ 0) →
        ∃ x ∈ Ioo (a-δ) (a+δ), deriv ((unitMesh n).arc w n) x = 0 ∧
          deriv (deriv ((unitMesh n).arc w n)) x < 0 ∧
          ∀ y ∈ Icc (a-δ) (a+δ), deriv ((unitMesh n).arc w n) y = 0 → y = x := by
  have second (h : ℝ → ℝ) (u : ℝ) : deriv (deriv (-h)) u = -deriv (deriv h) u := by
    rw [show deriv (-h) = -deriv h from funext fun _ ↦ deriv.neg,deriv.neg]
  obtain ⟨δ,hδ,c,hc,sub,good⟩ := exists_morse_window_of_minimum (-f) hf.neg ha
    (by rwa [deriv.neg,neg_eq_zero]) (by rwa [second,neg_pos]) hR
  refine ⟨δ,hδ,c,hc,sub,?_⟩
  filter_upwards [good] with n hn w close reg
  let M := unitMesh n
  have arc_neg : M.arc (-w) n = -M.arc w n := funext fun u ↦
    (M.map_arc (-(ContinuousLinearMap.id ℝ ℝ)) w n u).symm
  obtain ⟨x,hx,z,bend,uniq⟩ := hn (-w) (fun i hi ↦ by
    simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (f ((unitMesh n).knot i))] using close i hi) (fun i hi ↦ by
    simp only [velocity,Pi.neg_apply,smul_eq_mul,neg_sub_neg,mul_ne_zero_iff] at reg ⊢
    exact ⟨(reg i hi).1,sub_ne_zero.mpr (sub_ne_zero.mp (reg i hi).2).symm⟩)
  change deriv (M.arc (-w) n) x = 0 at z
  change 0 < deriv (deriv (M.arc (-w) n)) x at bend
  rw [arc_neg,deriv.neg,neg_eq_zero] at z
  rw [arc_neg,second,neg_pos] at bend
  refine ⟨x,hx,z,bend,fun y hy d ↦ uniq y hy ?_⟩
  change deriv (M.arc (-w) n) y = 0
  rw [arc_neg,deriv.neg,d,neg_zero]

private theorem eventually_regular_on_compact (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {K : Set ℝ} (compact : IsCompact K) (sub : K ⊆ Icc 0 1)
    (regular : ∀ u ∈ K, deriv f u ≠ 0) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℝ,
      (∀ i ≤ n+1, |w i-f ((unitMesh n).knot i)| ≤ c*(unitMesh n).step^2) →
      ∀ u ∈ K, deriv ((unitMesh n).arc w n) u ≠ 0 := by
  obtain ⟨ε,pos,lower⟩ := compact.exists_forall_le'
    (a := 0) (hf.continuous_deriv (by decide)).abs.continuousOn
    (fun u hu ↦ abs_pos.mpr (regular u hu))
  filter_upwards [eventually_deriv_close_of_quadratic_offsets f hf c pos] with n hn w close u hu eq
  have h := hn w close u (sub hu)
  rw [eq,zero_sub,abs_neg] at h
  exact h.not_ge (lower u hu)

/-- A common quadratic margin for all height events of a Morse band. Every
nonhorizontal choice of knots within the margin admits the event matching. -/
theorem exists_quadratic_margin_for_critical_parameters (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (A : Finset ℝ) (cover : ∀ u ∈ Icc (0:ℝ) 1, deriv f u = 0 ↔ u ∈ A)
    (morse : ∀ a ∈ A, a ∈ Ioo (0:ℝ) 1 ∧ deriv (deriv f) a ≠ 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ η > (0:ℝ), ∀ᶠ n : ℕ in atTop, let M := unitMesh n
      ∀ w : ℕ → ℝ, (∀ i ≤ n+1, |w i-f (M.knot i)| ≤ η*M.step^2) →
        (∀ i ≤ n, M.velocity w i ≠ 0) →
        ∃ matchCrit : A ≃ {u ∈ Icc (0:ℝ) 1 | deriv (M.arc w n) u = 0},
          ∀ a, |(matchCrit a).val-a.val| < ε ∧
            0 < deriv (deriv f) a.val * deriv (deriv (M.arc w n)) (matchCrit a).val := by
  classical
  have apart : ∀ᶠ r : ℝ in 𝓝 0, ∀ a b : A, a ≠ b → 2*r < |a.val-b.val| := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases eq : a = b
    · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
    have gap := abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_injective.ne eq))
    filter_upwards [eventually_lt_nhds (half_pos gap)] with r hr _
    linarith only [hr]
  obtain ⟨R,⟨separated,small⟩,hR⟩ := (((apart.and (eventually_lt_nhds pos)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  have windows (a : A) :
      ∃ δ ∈ Ioo (0:ℝ) R, ∃ c > (0:ℝ), Icc (a.val-δ) (a.val+δ) ⊆ Ioo 0 1 ∧
        ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℝ,
          (∀ i ≤ n+1, |w i-f ((unitMesh n).knot i)| ≤ c/4*(unitMesh n).step^2) →
          (∀ i ≤ n, (unitMesh n).velocity w i ≠ 0) →
          ∃ x ∈ Ioo (a.val-δ) (a.val+δ), deriv ((unitMesh n).arc w n) x = 0 ∧
            0 < deriv (deriv f) a.val * deriv (deriv ((unitMesh n).arc w n)) x ∧
            ∀ y ∈ Icc (a.val-δ) (a.val+δ), deriv ((unitMesh n).arc w n) y = 0 → y = x := by
    obtain ⟨ha,ne⟩ := morse a a.property
    have z := (cover a (Ioo_subset_Icc_self ha)).mpr a.property
    rcases ne.lt_or_gt with neg | hp
    · obtain ⟨δ,hδ,c,hc,sub,win⟩ := exists_morse_window_of_maximum f hf ha z neg hR
      refine ⟨δ,hδ,c,hc,sub,?_⟩
      filter_upwards [win] with n hn w close reg
      obtain ⟨x,hx,zx,b,only⟩ := hn w close reg
      exact ⟨x,hx,zx,mul_pos_of_neg_of_neg neg b,only⟩
    · obtain ⟨δ,hδ,c,hc,sub,win⟩ := exists_morse_window_of_minimum f hf ha z hp hR
      refine ⟨δ,hδ,c,hc,sub,?_⟩
      filter_upwards [win] with n hn w close reg
      obtain ⟨x,hx,zx,b,only⟩ := hn w close reg
      exact ⟨x,hx,zx,mul_pos hp b,only⟩
  choose δ radius c margin sub win using windows
  let K := Icc (0:ℝ) 1 \ ⋃ a : A, Ioo (a.val-δ a) (a.val+δ a)
  have compact : IsCompact K := isCompact_Icc.diff (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  have regular (u : ℝ) (hu : u ∈ K) : deriv f u ≠ 0 := by
    intro z
    let a : A := ⟨u,(cover u hu.1).mp z⟩
    exact hu.2 (mem_iUnion.mpr ⟨a,sub_lt_self _ (radius a).1,lt_add_of_pos_right _ (radius a).1⟩)
  have common : ∀ᶠ η : ℝ in 𝓝 0, ∀ a, η < c a/4 :=
    eventually_all.mpr fun a ↦ eventually_lt_nhds (by positivity [margin a])
  obtain ⟨η,margins,hη⟩ := ((common.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_all.mpr win,eventually_regular_on_compact f hf compact
    sdiff_subset regular η] with n good off
  intro M w close reg
  choose x loc zx same only using fun a ↦ good a w
    (fun i hi ↦ (close i hi).trans (mul_le_mul_of_nonneg_right (margins a).le (sq_nonneg _))) reg
  let m (a : A) : {u ∈ Icc (0:ℝ) 1 | deriv (M.arc w n) u = 0} :=
    ⟨x a,Ioo_subset_Icc_self (sub a (Ioo_subset_Icc_self (loc a))),zx a⟩
  have displacement (a : A) : |x a-a.val| < R := by
    rw [abs_lt]
    constructor <;> linarith only [(loc a).1,(loc a).2,(radius a).2]
  have inj : Function.Injective m := by
    intro a b eq
    by_contra ne
    have h : x a = x b := congrArg Subtype.val eq
    have triangle := abs_sub_le a.val (x a) b.val
    rw [abs_sub_comm a.val (x a),h] at triangle
    have da := displacement a
    rw [h] at da
    linarith only [separated a b ne,triangle,da,displacement b]
  have onto : Function.Surjective m := by
    intro y
    have mem : y.val ∈ ⋃ a : A, Ioo (a.val-δ a) (a.val+δ a) := by
      by_contra missing
      exact off w close _ ⟨y.property.1,missing⟩ y.property.2
    obtain ⟨a,ha⟩ := mem_iUnion.mp mem
    exact ⟨a,Subtype.ext (only a _ (Ioo_subset_Icc_self ha) y.property.2).symm⟩
  exact ⟨Equiv.ofBijective m ⟨inj,onto⟩,fun a ↦ ⟨(displacement a).trans small,same a⟩⟩

/-- All Morse critical parameters of a band on the unit interval correspond
bijectively to those of a perturbed rounded mesh. The matching stays inside
any requested tolerance and preserves the sign of the second derivative.
Marked knots, including the endpoints, may be held fixed. -/
theorem eventually_exists_equiv_critical_parameters (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (A : Finset ℝ) (cover : ∀ u ∈ Icc (0:ℝ) 1, deriv f u = 0 ↔ u ∈ A)
    (morse : ∀ a ∈ A, a ∈ Ioo (0:ℝ) 1 ∧ deriv (deriv f) a ≠ 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let M := unitMesh n
      ∀ fixed : Set ℕ, (∀ i ≤ n, i ∈ fixed → i+1 ∈ fixed → f (M.knot i) ≠ f (M.knot (i+1))) →
      ∃ w : ℕ → ℝ, EqOn w (f ∘ M.knot) fixed ∧ (∀ i, |w i-f (M.knot i)| < ε*M.step^2) ∧
        (∀ i ≤ n, M.velocity w i ≠ 0) ∧
        ∃ matchCrit : A ≃ {u ∈ Icc (0:ℝ) 1 | deriv (M.arc w n) u = 0},
          ∀ a, |(matchCrit a).val-a.val| < ε ∧
            0 < deriv (deriv f) a.val * deriv (deriv (M.arc w n)) (matchCrit a).val := by
  obtain ⟨c,hc,good⟩ := exists_quadratic_margin_for_critical_parameters f hf A cover morse pos
  filter_upwards [good] with n hn
  intro M fixed pinned
  obtain ⟨w,keep,close,reg,_⟩ := M.exists_regular_mesh_heights (f ∘ M.knot) n fixed pinned
    (mul_pos (lt_min hc pos) (sq_pos_of_pos M.step_pos))
  exact ⟨w,keep,fun i ↦ (close i).trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)),
    reg,hn w (fun i _ ↦ (close i).le.trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))) reg⟩

end Turaev94.RibbonGraphs.RoundedMesh
