/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.RoundedMesh
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Height perturbations at the knots of a rounded mesh

A single scalar perturbation avoids every horizontal chord of a finite mesh,
including a closing chord. Knots in prescribed collars stay fixed. On a Morse
window a lower curvature bound controls the second differences even after
perturbation, so rounding produces exactly one simple minimum between the two
outer chords. Applying the estimates to the negative height treats maxima.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RoundedMesh

open Set Filter
open scoped ContDiff

/-- Perturb knot heights within any positive tolerance, fixing marked knots.
The finite list of chords may include the seam from the last knot to the first. -/
theorem exists_perturbed_heights {ι : Type*} [Countable ι] (z : ι → ℝ) (fixed : Set ι)
    (edges : Finset (ι × ι)) (distinct : ∀ e ∈ edges, e.1 ≠ e.2)
    (pinned : ∀ e ∈ edges, e.1 ∈ fixed → e.2 ∈ fixed → z e.1 ≠ z e.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ι → ℝ, EqOn w z fixed ∧ (∀ i, |w i - z i| < ε) ∧
      ∀ e ∈ edges, w e.1 ≠ w e.2 := by
  classical
  obtain ⟨idx,inj⟩ := exists_injective_nat ι
  let weight (i : ι) : ℝ := if i ∈ fixed then 0 else (((idx i) : ℝ) + 1)⁻¹
  have bounds (i : ι) : weight i ∈ Icc 0 1 := by
    dsimp only [weight]
    split_ifs
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨by positivity,inv_le_one_of_one_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) (idx i)])⟩
  let bad := edges.image fun e ↦ (z e.2 - z e.1) / (weight e.1 - weight e.2)
  obtain ⟨scale,hscale,avoid⟩ := (Ioo_infinite hε).exists_notMem_finset bad
  refine ⟨fun i ↦ z i + scale * weight i,fun i hi ↦ by simp [weight,hi],?_,?_⟩
  · intro i
    rw [add_sub_cancel_left,abs_of_nonneg (mul_nonneg hscale.1.le (bounds i).1)]
    exact (mul_le_of_le_one_right hscale.1.le (bounds i).2).trans_lt hscale.2
  · intro e he eq
    have prod : scale * (weight e.1 - weight e.2) = z e.2 - z e.1 := by linear_combination eq
    by_cases same : weight e.1 = weight e.2
    · rw [same,sub_self,mul_zero] at prod
      by_cases h₁ : e.1 ∈ fixed <;> by_cases h₂ : e.2 ∈ fixed
      · exact pinned e he h₁ h₂ (by linarith only [prod])
      · simp [weight,h₁,h₂] at same
        linarith only [same, Nat.cast_nonneg (α := ℝ) (idx e.2)]
      · simp [weight,h₁,h₂] at same
        linarith only [same, Nat.cast_nonneg (α := ℝ) (idx e.1)]
      · have index : (idx e.1) = (idx e.2) := by simpa [weight,h₁,h₂] using same
        exact distinct e he (inj index)
    · exact avoid (Finset.mem_image.mpr ⟨e,he,((eq_div_iff (sub_ne_zero.mpr same)).mpr prod).symm⟩)

/-- The second difference of three consecutive height samples is bounded
below by the curvature bound times the squared mesh step. -/
theorem le_secondDifference_of_le_deriv_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {x h b : ℝ} (hh : 0 < h)
    (curvature : ∀ u ∈ Icc x (x+h+h), b ≤ deriv (deriv f) u) :
    b*h^2 ≤ (f (x+h+h) - f (x+h)) - (f (x+h) - f x) := by
  have df := hf.differentiable (by decide)
  have df' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have ddf := df'.differentiable (by decide)
  have growth := (convex_Icc x (x+h+h)).mul_sub_le_image_sub_of_le_deriv
    ddf.continuous.continuousOn ddf.differentiableOn (fun y hy ↦ curvature y (interior_subset hy))
  let g (u : ℝ) := f (u+h) - f u
  have dg (u : ℝ) : HasDerivAt g (deriv f (u+h) - deriv f u) u :=
    ((df (u+h)).hasDerivAt.comp u ((hasDerivAt_id u).add_const h)).sub (df u).hasDerivAt |>.congr_deriv
      (by simp)
  have diff : Differentiable ℝ g := fun u ↦ (dg u).differentiableAt
  have hxh : x ≤ x+h := by linarith
  have bound (u : ℝ) (hu : u ∈ interior (Icc x (x+h))) : b*h ≤ deriv g u := by
    obtain ⟨lo,hi⟩ := interior_subset hu
    rw [(dg u).deriv]
    simpa only [add_sub_cancel_left] using growth u ⟨lo,by linarith⟩ (u+h)
      ⟨by linarith,by linarith⟩ (by linarith)
  have est := (convex_Icc x (x+h)).mul_sub_le_image_sub_of_le_deriv diff.continuous.continuousOn
    diff.differentiableOn bound x ⟨le_rfl,hxh⟩ (x+h) ⟨hxh,le_rfl⟩ hxh
  simpa only [g,add_sub_cancel_left,pow_two,mul_assoc] using est

/-- Offsets of size at most one quarter of the curvature margin times the
squared mesh step preserve a full linear margin between successive slopes. -/
theorem le_velocity_sub_of_morse_window (M : RoundedMesh) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (w : ℕ → ℝ) {i : ℕ} {c : ℝ}
    (curvature : ∀ u ∈ Icc (M.knot i) (M.knot (i+2)), 2*c ≤ deriv (deriv f) u)
    (close : ∀ j ∈ Finset.Icc i (i+2), |w j - f (M.knot j)| ≤ c / 4 * M.step^2) :
    c*M.step ≤ M.velocity w (i+1) - M.velocity w i := by
  have est := le_secondDifference_of_le_deriv_deriv f hf M.step_pos
    (x := M.knot i) (b := 2*c) (by simpa only [knot_succ] using curvature)
  rw [← M.knot_succ i,← M.knot_succ (i+1)] at est
  have e₀ := (abs_le.mp (close i (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))).1
  have e₁ := (abs_le.mp (close (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))).2
  have e₂ := (abs_le.mp (close (i+2) (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))).1
  simp only [velocity,smul_eq_mul,← div_eq_inv_mul]
  rw [← sub_div,le_div_iff₀ M.step_pos]
  linarith only [est,e₀,e₁,e₂]

private theorem exists_unique_flip {v : ℕ → ℝ} {l r : ℕ} (lr : l ≤ r)
    (left : v l < 0) (right : 0 < v r) (regular : ∀ i ∈ Finset.Icc l r, v i ≠ 0)
    (inc : ∀ i ∈ Finset.Ico l r, v i < v (i+1)) :
    ∃ j ∈ Finset.Ico l r, v j < 0 ∧ 0 < v (j+1) ∧
      ∀ i ∈ Finset.Ico l r, v i * v (i+1) < 0 → i = j := by
  classical
  have pos : ∃ k, l ≤ k ∧ 0 < v k := ⟨r,lr,right⟩
  let k := Nat.find pos
  have hk : l ≤ k ∧ 0 < v k := Nat.find_spec pos
  have kr : k ≤ r := Nat.find_min' pos ⟨lr,right⟩
  have lk : l < k := lt_of_le_of_ne hk.1 fun h ↦ left.asymm (h ▸ hk.2)
  have neg (i : ℕ) (li : l ≤ i) (ik : i < k) : v i < 0 :=
    lt_of_le_of_ne (le_of_not_gt (fun h ↦ Nat.find_min pos ik ⟨li,h⟩))
      (regular i (Finset.mem_Icc.mpr ⟨li,ik.le.trans kr⟩))
  have after (i : ℕ) (ki : k ≤ i) (ir : i ≤ r) : 0 < v i := by
    induction i, ki using Nat.le_induction with
    | base => exact hk.2
    | succ i ki ih => exact (ih (by omega)).trans (inc i (Finset.mem_Ico.mpr ⟨by omega,by omega⟩))
  have succ' : k-1+1 = k := by omega
  refine ⟨k-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,neg _ (by omega) (by omega),succ' ▸ hk.2,?_⟩
  intro i hi flip
  obtain ⟨li,ir⟩ := Finset.mem_Ico.mp hi
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact flip.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg _ li (by omega)).le
      (neg _ (by omega) (by omega)).le)
  · exact flip.not_ge (mul_nonneg (after _ (by omega) ir.le).le (after _ (by omega) (by omega)).le)

/-- In a positive-curvature window whose end chords descend and ascend,
the perturbed rounded mesh has exactly one critical parameter. Its second
derivative is positive. The closed search interval includes the straight
middle of both end chords. -/
theorem exists_unique_minimum_of_morse_window (M : RoundedMesh) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (w : ℕ → ℝ) {l r n : ℕ} (lr : l ≤ r) (rn : r ≤ n) {c : ℝ}
    (hc : 0 < c) (curvature : ∀ u ∈ Icc (M.knot l) (M.knot (r+1)), 2*c ≤ deriv (deriv f) u)
    (close : ∀ j ∈ Finset.Icc l (r+1), |w j - f (M.knot j)| ≤ c / 4 * M.step^2)
    (regular : ∀ i ≤ n, M.velocity w i ≠ 0)
    (left : M.velocity w l < 0) (right : 0 < M.velocity w r) :
    ∃ x ∈ Icc (M.knot l+M.radius) (M.knot (r+1)-M.radius),
      deriv (M.arc w n) x = 0 ∧ 0 < deriv (deriv (M.arc w n)) x ∧
      ∀ y ∈ Icc (M.knot l+M.radius) (M.knot (r+1)-M.radius),
        deriv (M.arc w n) y = 0 → y = x := by
  have mono : Monotone M.knot := fun _ _ ij ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast ij) M.step_pos.le
  have inc (i : ℕ) (hi : i ∈ Finset.Ico l r) : M.velocity w i < M.velocity w (i+1) := by
    obtain ⟨li,ir⟩ := Finset.mem_Ico.mp hi
    have bound := M.le_velocity_sub_of_morse_window f hf w (i := i)
      (fun u hu ↦ curvature u ⟨(mono li).trans hu.1,hu.2.trans (mono (by omega))⟩)
      (fun j hj ↦ by
        obtain ⟨a,b⟩ := Finset.mem_Icc.mp hj
        exact close j (Finset.mem_Icc.mpr ⟨li.trans a,by omega⟩))
    exact sub_pos.mp ((mul_pos hc M.step_pos).trans_le bound)
  obtain ⟨j,hj,down,up,unique⟩ := exists_unique_flip lr left right
    (fun i hi ↦ regular i ((Finset.mem_Icc.mp hi).2.trans rn)) inc
  obtain ⟨lj,jr⟩ := Finset.mem_Ico.mp hj
  obtain ⟨x,hx,crit,bend,only⟩ := M.exists_unique_extremum_on_window w
    (n := n) (by omega : j+1 ≤ n) (mul_neg_of_neg_of_pos down up)
  have xl : M.knot l + M.radius ≤ x := by
    have le := mono lj
    rw [M.knot_succ] at hx
    linarith only [le,hx.1,M.separated]
  have xr : x ≤ M.knot (r+1)-M.radius := by
    have le := mono (show j+1 ≤ r by omega)
    rw [M.knot_succ r]
    linarith only [le,hx.2,M.separated]
  refine ⟨x,⟨xl,xr⟩,crit,pos_of_mul_pos_left bend (sub_nonneg.mpr (down.le.trans up.le)),?_⟩
  intro y hy hz
  obtain ⟨i,_,win,flip⟩ := M.exists_window_of_critical w n regular hz
  have li : l ≤ i := by
    by_contra! lt
    have le := mono (show i+1 ≤ l by omega)
    linarith only [le,win.2,hy.1]
  have ir : i < r := by
    by_contra! le
    have hk := mono (Nat.succ_le_succ le)
    linarith only [hk,win.1,hy.2]
  obtain rfl := unique i (Finset.mem_Ico.mpr ⟨li,ir⟩) flip
  exact only y (Ioo_subset_Icc_self win) hz

/-- Nonhorizontal perturbations can be chosen to retain the sign of every
original nonhorizontal chord. Protected knots can include entire endpoint
collars, provided their pinned chords already have nonzero slope. -/
theorem exists_regular_mesh_heights (M : RoundedMesh) (z : ℕ → ℝ) (n : ℕ)
    (fixed : Set ℕ) (pinned : ∀ i ≤ n, i ∈ fixed → i+1 ∈ fixed → z i ≠ z (i+1))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ w : ℕ → ℝ, EqOn w z fixed ∧ (∀ i, |w i-z i| < ε) ∧
      (∀ i ≤ n, M.velocity w i ≠ 0) ∧ ∀ i ≤ n, M.velocity z i ≠ 0 →
        0 < M.velocity w i * M.velocity z i := by
  classical
  let edges := (Finset.range (n+1)).image fun i ↦ (i,i+1)
  have sep : ∀ᶠ δ : ℝ in nhds 0, ∀ i ∈ Finset.range (n+1), z (i+1) ≠ z i →
      2*δ < |z (i+1)-z i| := by
    apply (Finset.range (n+1)).eventually_all.mpr
    intro i _
    by_cases eq : z (i+1) = z i
    · exact Filter.Eventually.of_forall fun _ ne ↦ (ne eq).elim
    have h := abs_pos.mpr (sub_ne_zero.mpr eq)
    filter_upwards [eventually_lt_nhds (half_pos h)] with δ hδ _
    linarith only [hδ]
  obtain ⟨δ,⟨gap,small⟩,hδ⟩ := (((sep.and (eventually_lt_nhds pos)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  obtain ⟨w,fix,close,reg⟩ := exists_perturbed_heights z fixed edges
    (fun _ he ↦ by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact Nat.ne_of_lt (Nat.lt_succ_self i))
    (fun _ he ↦ by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact pinned i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hδ
  have mem (i : ℕ) (hi : i ≤ n) : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have nonzero (i : ℕ) (hi : i ≤ n) : M.velocity w i ≠ 0 :=
    mul_ne_zero (inv_ne_zero M.step_pos.ne')
      (sub_ne_zero.mpr (reg (i,i+1) (Finset.mem_image.mpr ⟨i,mem i hi,rfl⟩)).symm)
  refine ⟨w,fix,fun i ↦ (close i).trans small,nonzero,?_⟩
  intro i hi hv
  have ne : z (i+1) ≠ z i := sub_ne_zero.mp (right_ne_zero_of_mul (show
    M.step⁻¹ * (z (i+1) - z i) ≠ 0 from hv))
  have h := gap i (mem i hi) ne
  have a := abs_lt.mp (close i)
  have b := abs_lt.mp (close (i+1))
  have prod : 0 < (w (i+1)-w i)*(z (i+1)-z i) := by
    rcases ne.lt_or_gt with lt | lt
    · rw [abs_of_neg (sub_neg.mpr lt)] at h
      exact mul_pos_of_neg_of_neg (by linarith only [a.1,b.2,h]) (sub_neg.mpr lt)
    · rw [abs_of_pos (sub_pos.mpr lt)] at h
      exact mul_pos (by linarith only [a.2,b.1,h]) (sub_pos.mpr lt)
  simpa only [velocity,smul_eq_mul,mul_mul_mul_comm M.step⁻¹ _ M.step⁻¹ _] using
    mul_pos (mul_pos (inv_pos.mpr M.step_pos) (inv_pos.mpr M.step_pos)) prod

/-- Away from the turning windows, a height derivative of constant strict
sign gives a chord of that sign. This criterion applies before rounding. -/
theorem velocity_pos_of_deriv_pos (M : RoundedMesh) (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (i : ℕ) (pos : ∀ u ∈ Ioo (M.knot i) (M.knot (i+1)), 0 < deriv f u) :
    0 < M.velocity (f ∘ M.knot) i := by
  have lt : M.knot i < M.knot (i+1) := by rw [M.knot_succ]; exact lt_add_of_pos_right _ M.step_pos
  obtain ⟨u,hu,slope⟩ := exists_deriv_eq_slope f lt hf.continuous.continuousOn hf.differentiableOn
  have gap : M.knot (i+1)-M.knot i = M.step := by rw [M.knot_succ]; ring
  simpa only [velocity,Function.comp_apply,smul_eq_mul,← div_eq_inv_mul,← gap,← slope] using pos u hu

/-- On a negative-curvature window the unique sign change gives a single
nondegenerate maximum of the rounded height. -/
theorem exists_unique_maximum_of_morse_window (M : RoundedMesh) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (w : ℕ → ℝ) {l r n : ℕ} (lr : l ≤ r) (rn : r ≤ n) {c : ℝ}
    (hc : 0 < c) (curvature : ∀ u ∈ Icc (M.knot l) (M.knot (r+1)), deriv (deriv f) u ≤ -(2*c))
    (close : ∀ j ∈ Finset.Icc l (r+1), |w j - f (M.knot j)| ≤ c / 4 * M.step^2)
    (regular : ∀ i ≤ n, M.velocity w i ≠ 0)
    (left : 0 < M.velocity w l) (right : M.velocity w r < 0) :
    ∃ x ∈ Icc (M.knot l+M.radius) (M.knot (r+1)-M.radius),
      deriv (M.arc w n) x = 0 ∧ deriv (deriv (M.arc w n)) x < 0 ∧
      ∀ y ∈ Icc (M.knot l+M.radius) (M.knot (r+1)-M.radius),
        deriv (M.arc w n) y = 0 → y = x := by
  have vel (i : ℕ) : M.velocity (-w) i = -M.velocity w i := by
    simp only [velocity,Pi.neg_apply,smul_eq_mul]
    ring
  have negArc (k : ℕ) : M.arc (-w) k = -M.arc w k := by
    induction k with
    | zero => funext x; simp [arc,vel,add_comm]
    | succ k ih =>
      funext x
      simp only [arc,Pi.neg_apply,ih,vel,smul_eq_mul]
      ring
  have second (g : ℝ → ℝ) (u : ℝ) : deriv (deriv (-g)) u = - deriv (deriv g) u := by
    rw [show deriv (-g) = -deriv g from funext fun _ ↦ deriv.neg,deriv.neg]
  obtain ⟨x,hx,z,sgn,uniq⟩ := M.exists_unique_minimum_of_morse_window (-f) hf.neg (-w) lr rn hc
    (fun u hu ↦ by rw [second]; linarith only [curvature u hu])
    (fun j hj ↦ by simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (f (M.knot j))] using close j hj)
    (fun i hi ↦ by rw [vel]; exact neg_ne_zero.mpr (regular i hi))
    (by rwa [vel,neg_lt_zero]) (by rwa [vel,neg_pos])
  rw [negArc,deriv.neg,neg_eq_zero] at z
  rw [negArc,second,neg_pos] at sgn
  exact ⟨x,hx,z,sgn,fun y hy d ↦ uniq y hy (by rw [negArc,deriv.neg,d,neg_zero])⟩

end Turaev94.RibbonGraphs.RoundedMesh
