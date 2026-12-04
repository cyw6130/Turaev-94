/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalPants
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The two smoothings of the waist of the embedded pants

Expand each inner boundary towards the unit circle about its own hole and
shrink the outer boundary towards their union. Round off the common tangent
point in the two different ways. In the pants chart the two resulting core
pictures agree outside the central disk.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.EmbeddedPants

open Real Set RibbonGraphs Function
open scoped ContDiff

noncomputable section

private def gate (x : ℝ) := smoothTransition (16*x-1)
private def smoothAbs (x : ℝ) := 1/8 + gate x * (x-1/8) + gate (-x) * (-x-1/8)

private theorem smoothAbs_bounds (x : ℝ) (hx : |x| ≤ 1) :
    0 < smoothAbs x ∧ |x| ≤ smoothAbs x ∧ smoothAbs x ≤ 1 ∧
      (smoothAbs x = |x| ∨ smoothAbs x ≤ 1/8) := by
  have posCase (v : ℝ) (hv : 0 ≤ v) (bound : v ≤ 1) :
      0 < smoothAbs v ∧ v ≤ smoothAbs v ∧ smoothAbs v ≤ 1 ∧
      (smoothAbs v = v ∨ smoothAbs v ≤ 1/8) := by
    have negGate : gate (-v) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp only [smoothAbs,negGate,zero_mul,add_zero]
    by_cases high : 1/8 ≤ v
    · rw [show gate v = 1 from smoothTransition.one_of_one_le (by linarith)]
      exact ⟨by linarith,by linarith,by linarith,Or.inl (by linarith)⟩
    · have low := le_of_not_ge high
      have w : 0 ≤ gate v := smoothTransition.nonneg _
      have W : gate v ≤ 1 := smoothTransition.le_one _
      have lo := mul_nonneg (sub_nonneg.mpr W) (sub_nonneg.mpr low)
      have hi := mul_nonpos_of_nonneg_of_nonpos w (sub_nonpos.mpr low)
      by_cases small : v ≤ 1/16
      · rw [show gate v = 0 from smoothTransition.zero_of_nonpos (by linarith)]
        exact ⟨by norm_num,by linarith,by norm_num,Or.inr (by norm_num)⟩
      · exact ⟨by nlinarith,by nlinarith,by linarith,Or.inr (by linarith)⟩
  rcases le_total 0 x with pos | neg
  · rw [abs_of_nonneg pos] at hx ⊢
    exact posCase x pos hx
  · have negEq : smoothAbs (-x) = smoothAbs x := by dsimp [smoothAbs]; rw [neg_neg]; ring
    rw [abs_of_nonpos neg] at hx ⊢
    simpa only [negEq] using posCase (-x) (neg_nonneg.mpr neg) hx

private def joinedRadius (t : ℝ) := 2*smoothAbs (cos t)
private def splitRadius (z : ℂ) (t : ℝ) := 1 - smoothTransition (1-16*Complex.normSq (circleMap z 1 t))/8

private theorem joined_smooth : ContDiff ℝ ∞ joinedRadius := by
  have h : ContDiff ℝ ∞ gate := smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id |>.sub contDiff_const)
  have hs : ContDiff ℝ ∞ smoothAbs := (contDiff_const.add (h.mul (contDiff_id.sub contDiff_const))).add
    ((h.comp contDiff_id.neg).mul (contDiff_id.neg.sub contDiff_const))
  exact contDiff_const.mul (hs.comp contDiff_cos)

private theorem split_smooth (z : ℂ) : ContDiff ℝ ∞ (splitRadius z) := by
  have circ := contDiff_circleMap z 1 (n := (⊤ : ℕ∞))
  have sq : ContDiff ℝ ∞ (fun t ↦ Complex.normSq (circleMap z 1 t)) :=
    ((Complex.reCLM.contDiff.comp circ).mul (Complex.reCLM.contDiff.comp circ)).add
      ((Complex.imCLM.contDiff.comp circ).mul (Complex.imCLM.contDiff.comp circ))
  exact contDiff_const.sub ((smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul sq))).div_const _)

private theorem split_bounds (z : ℂ) (t : ℝ) :
    7/8 ≤ splitRadius z t ∧ splitRadius z t ≤ 1 := by
  unfold splitRadius
  constructor <;> linarith [smoothTransition.nonneg (1-16*Complex.normSq (circleMap z 1 t)),
    smoothTransition.le_one (1-16*Complex.normSq (circleMap z 1 t))]

private theorem split_unchanged (z : ℂ) (t : ℝ) (h : 1/4 ≤ ‖circleMap z 1 t‖) :
    splitRadius z t = 1 := by
  have sq := Complex.sq_norm (circleMap z 1 t)
  simp only [splitRadius,smoothTransition.zero_of_nonpos (show 1-16*Complex.normSq (circleMap z 1 t) ≤ 0 by nlinarith),
    zero_div,sub_zero]

private theorem split_mem {z : ℂ} (hz : z = -1 ∨ z = 1) {R : ℝ} (lo : 1/4 ≤ R) (hi : R ≤ 1) (t : ℝ) :
    circleMap z R t ∈ pantsDomain := by
  have rad := Metric.mem_sphere.mp (circleMap_mem_sphere z (show 0 ≤ R by linarith) t)
  let w := circleMap z R t
  have bound := dist_triangle w z 0
  have sep := dist_triangle (-z) w z
  rw [dist_comm (-z) w] at sep
  change dist w z = R at rad
  rcases hz with rfl | rfl <;>
    norm_num [dist_eq_norm,sub_neg_eq_add] at bound sep rad <;>
    change ‖w‖ ≤ 3 ∧ 1/4 ≤ ‖w+1‖ ∧ 1/4 ≤ ‖w-1‖ <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem joined_mem {t R : ℝ} (lo : 2*|cos t| ≤ R) (hi : R ≤ 3) :
    circleMap 0 R t ∈ pantsDomain := by
  let z := circleMap 0 R t
  have pos : 0 ≤ R := by linarith [abs_nonneg (cos t)]
  have re : z.re = R*cos t := circleMap_zero_re _ _
  have hz : ‖z‖ = R := by simp [z,abs_of_nonneg pos]
  have high := (abs_le.mp (show |cos t| ≤ R/2 by linarith))
  have plus := Complex.sq_norm (z+1)
  have minus := Complex.sq_norm (z-1)
  have norm := Complex.sq_norm z
  rw [hz] at norm
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,add_zero,sub_zero] at plus minus norm
  change ‖z‖ ≤ 3 ∧ 1/4 ≤ ‖z+1‖ ∧ 1/4 ≤ ‖z-1‖
  refine ⟨hz ▸ hi,?_,?_⟩
  · nlinarith [mul_nonneg pos (show 0 ≤ R+2*cos t by linarith),norm_nonneg (z+1)]
  · nlinarith [mul_nonneg pos (show 0 ≤ R-2*cos t by linarith),norm_nonneg (z-1)]

private theorem dist_radii (z : ℂ) (a b t : ℝ) :
    dist (circleMap z a t) (circleMap z b t) = |a-b| := by
  rw [dist_eq_norm,show circleMap z a t-circleMap z b t = circleMap 0 (a-b) t by
    simp [circleMap]; ring,norm_circleMap_zero]

private theorem split_far (z : ℂ) (t : ℝ) :
    1/2 ≤ ‖circleMap z (splitRadius z t) t‖ → splitRadius z t = 1 := by
  intro far
  apply split_unchanged
  have d := dist_triangle (circleMap z (splitRadius z t) t) (circleMap z 1 t) 0
  rw [dist_radii,abs_of_nonpos (sub_nonpos.mpr (split_bounds z t).2)] at d
  simp only [dist_zero_right] at d
  linarith [(split_bounds z t).1]

private theorem split_exterior (z x : ℂ) (far : 1/2 ≤ ‖x‖) :
    x ∈ range (fun t ↦ circleMap z (splitRadius z t) t) ↔ x ∈ Metric.sphere z 1 := by
  constructor
  · rintro ⟨t,rfl⟩
    dsimp only
    rw [split_far z t far]
    exact circleMap_mem_sphere _ zero_le_one _
  · intro hx
    have mem : x ∈ range (circleMap z 1) := by simpa using hx
    obtain ⟨t,rfl⟩ := mem
    exact ⟨t,by dsimp only; rw [split_unchanged z t (by linarith)]⟩

private theorem joined_exterior (x : ℂ) (far : 1/2 ≤ ‖x‖) :
    x ∈ range (fun t ↦ circleMap 0 (joinedRadius t) t) ↔
      x ∈ Metric.sphere (-1) 1 ∪ Metric.sphere 1 1 := by
  have calcSphere (r t : ℝ) (hr : 0 < r) :
      circleMap 0 r t ∈ Metric.sphere (-1) 1 ∪ Metric.sphere 1 1 ↔ r = 2*|cos t| := by
    let z := circleMap 0 r t
    have hz : ‖z‖ = r := by simp [z,abs_of_pos hr]
    have re : z.re = r*cos t := circleMap_zero_re _ _
    have plus := Complex.sq_norm (z+1)
    have minus := Complex.sq_norm (z-1)
    have norm := Complex.sq_norm z
    rw [hz] at norm
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,add_zero,sub_zero] at plus minus norm
    change dist z (-1) = 1 ∨ dist z 1 = 1 ↔ _
    rw [dist_eq_norm,dist_eq_norm,sub_neg_eq_add]
    constructor
    · rintro (h|h)
      · rw [h] at plus
        have eq : r * (r + 2*cos t) = 0 := by nlinarith
        have zero := (mul_eq_zero.mp eq).resolve_left hr.ne'
        rw [abs_of_nonpos (by linarith)]; linarith
      · rw [h] at minus
        have eq : r * (r - 2*cos t) = 0 := by nlinarith
        have zero := (mul_eq_zero.mp eq).resolve_left hr.ne'
        rw [abs_of_nonneg (by linarith)]; linarith
    · intro h
      rcases le_total (cos t) 0 with neg | pos
      · left
        rw [abs_of_nonpos neg] at h
        nlinarith [mul_eq_zero_of_left (show r+2*cos t = 0 by linarith) r,norm_nonneg (z+1)]
      · right
        rw [abs_of_nonneg pos] at h
        nlinarith [mul_eq_zero_of_left (show r-2*cos t = 0 by linarith) r,norm_nonneg (z-1)]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨pos,_,_,eq | small⟩ := smoothAbs_bounds _ (abs_cos_le_one t)
    · exact (calcSphere _ t (by dsimp [joinedRadius]; positivity)).mpr (congrArg (2*·) eq)
    · simp only [norm_circleMap_zero,joinedRadius,abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) pos)] at far
      linarith
  · intro mem
    have pos : 0 < ‖x‖ := by linarith
    have hit : x ∈ range (circleMap 0 ‖x‖) := by simp
    obtain ⟨t,ht⟩ := hit
    have eq := (calcSphere ‖x‖ t pos).mp (ht.symm ▸ mem)
    obtain ⟨_,lower,_,he | small⟩ := smoothAbs_bounds _ (abs_cos_le_one t)
    · exact ⟨t,by dsimp only; rw [joinedRadius,he,← eq,ht]⟩
    · linarith

private def radiusAt (z : ℂ) (t y : ℝ) := 1/4+y*(splitRadius z t-1/4)

private theorem radiusAt_bounds (z : ℂ) (t : ℝ) {y : ℝ} (hy : y ∈ Icc 0 1) :
    1/4 ≤ radiusAt z t y ∧ radiusAt z t y ≤ splitRadius z t := by
  have diff : 0 ≤ splitRadius z t-1/4 := by linarith [(split_bounds z t).1]
  dsimp [radiusAt]
  exact ⟨by linarith [mul_nonneg hy.1 diff],by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) diff]⟩

private theorem split_period (z : ℂ) : Periodic (splitRadius z) (2*π) :=
  fun t ↦ by simp only [splitRadius,periodic_circleMap _ _ t]

private def sweep (z : ℂ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ circleMap z (radiusAt z p.1 p.2) p.1) '' (Icc 0 (2*π) ×ˢ Icc 0 1)

private theorem compact_sweep (z : ℂ) : IsCompact (sweep z) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  let r (p : ℝ × ℝ) := radiusAt z p.1 p.2
  have cr : Continuous r := continuous_const.add (continuous_snd.mul (((split_smooth z).continuous.comp continuous_fst).sub continuous_const))
  change Continuous (fun p : ℝ × ℝ ↦ z + (r p : ℂ)*Complex.exp (p.1*Complex.I))
  fun_prop

private theorem mem_sweep (z : ℂ) (t : ℝ) {y : ℝ} (hy : y ∈ Icc 0 1) :
    circleMap z (radiusAt z t y) t ∈ sweep z := by
  have per : Periodic (fun u ↦ circleMap z (radiusAt z u y) u) (2*π) := by
    intro u
    simp only [radiusAt,split_period z u,periodic_circleMap _ _ u]
  obtain ⟨v,hv,eq⟩ := per.exists_mem_Ico₀ two_pi_pos t
  exact ⟨(v,y),⟨Ico_subset_Icc_self hv,hy⟩,eq.symm⟩

private theorem sweep_subset (z : ℂ) (hz : z = -1 ∨ z = 1) : sweep z ⊆ pantsDomain := by
  rintro _ ⟨p,⟨_,hy⟩,rfl⟩
  have bound := radiusAt_bounds z p.1 hy
  exact split_mem hz bound.1 (bound.2.trans (split_bounds z p.1).2) _

private theorem disjoint_sweeps : Disjoint (sweep (-1)) (sweep 1) := by
  have disk {z w : ℂ} (hw : w ∈ sweep z) : ‖w-z‖ ≤ 1 := by
    obtain ⟨p,⟨_,hy⟩,rfl⟩ := hw
    have bound := radiusAt_bounds z p.1 hy
    change ‖circleMap z _ _ - z‖ ≤ 1
    rw [circleMap_sub_center,norm_circleMap_zero,abs_of_nonneg (by linarith [bound.1])]
    exact bound.2.trans (split_bounds z p.1).2
  apply disjoint_left.mpr
  intro w left right
  have hp := disk left
  have hm := disk right
  rw [sub_neg_eq_add] at hp
  have plus := Complex.sq_norm (w+1)
  have minus := Complex.sq_norm (w-1)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,add_zero,sub_zero] at plus minus
  have zero : w = 0 := by
    apply Complex.ext <;> change _ = 0 <;> nlinarith [sq_nonneg w.re,sq_nonneg w.im,
      norm_nonneg (w+1),norm_nonneg (w-1),sq_le_sq' (by linarith [norm_nonneg (w+1)]) hp,
      sq_le_sq' (by linarith [norm_nonneg (w-1)]) hm]
  rw [zero] at right
  obtain ⟨p,⟨_,hy⟩,eq⟩ := right
  let R := radiusAt 1 p.1 p.2
  have eq' : circleMap 1 R p.1 = 0 := eq
  have bound := radiusAt_bounds 1 p.1 hy
  have rad := Metric.mem_sphere.mp (circleMap_mem_sphere (1:ℂ) (show 0 ≤ R by linarith [bound.1]) p.1)
  rw [eq'] at rad
  norm_num at rad
  rw [← rad] at eq'
  have radius : splitRadius 1 p.1 = 7/8 := by norm_num [splitRadius,eq']
  have hi : R ≤ splitRadius 1 p.1 := bound.2
  linarith

/-- Isotope the incoming pair of boundary circles and the outgoing boundary
circle separately inside a prescribed neighborhood of the pants. After these
motions their point sets coincide outside the image of the central half-unit
disk. One ambient isotopy acts on both incoming circles simultaneously. -/
theorem exists_common_boundary_exterior (P : EmbeddedPants) {U : Set Space}
    (op : IsOpen U) (inside : P.chart '' pantsDomain ⊆ U) :
    ∃ J K : SpaceIsotopy,
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, J.forward (v,x) = x ∧ K.forward (v,x) = x) ∧
      let incoming (z : ℂ) := range (fun t ↦ J.forward (1,P.chart (circleMap z (1/4) t)))
      let outgoing := range (fun t ↦ K.forward (1,P.chart (circleMap 0 3 t)))
      ∀ x ∉ P.chart '' (pantsDomain ∩ Metric.ball 0 (1/2)),
        (x ∈ incoming (-1) ∪ incoming 1 ↔ x ∈ outgoing) := by
  let L := P.chart '' sweep (-1)
  let R := P.chart '' sweep 1
  have sep : Disjoint L R := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact disjoint_left.mp disjoint_sweeps hx ((P.embedded (sweep_subset _ (.inr rfl) hy)
      (sweep_subset _ (.inl rfl) hx) e) ▸ hy)
  obtain ⟨V,W,openV,openW,lV,rW,away⟩ :=
    normal_separation ((compact_sweep (-1)).image P.smooth.continuous).isClosed
      ((compact_sweep 1).image P.smooth.continuous).isClosed sep
  have moveSplit (z : ℂ) (hz : z = -1 ∨ z = 1) {O : Set Space} (oo : IsOpen O)
      (sub : P.chart '' sweep z ⊆ O) := P.exists_isotopy_circle_to_radial z (1/4) (by norm_num)
    (splitRadius z) (split_smooth z) (split_period z) (fun t ↦ by linarith [(split_bounds z t).1])
    (fun t ↦ by linarith [(split_bounds z t).1])
    (fun t y hy ↦ sweep_subset z hz (mem_sweep z t hy)) (op.inter oo)
    (fun t y hy ↦ ⟨inside ⟨_,sweep_subset z hz (mem_sweep z t hy),rfl⟩,sub ⟨_,mem_sweep z t hy,rfl⟩⟩)
  obtain ⟨A,fixA,actA⟩ := moveSplit (-1) (.inl rfl) openV lV
  obtain ⟨B,fixB,actB⟩ := moveSplit 1 (.inr rfl) openW rW
  have jm (t y : ℝ) (hy : y ∈ Icc 0 1) : circleMap 0 (3+y*(joinedRadius t-3)) t ∈ pantsDomain := by
    obtain ⟨_,low,hi,_⟩ := smoothAbs_bounds _ (abs_cos_le_one t)
    apply joined_mem <;> dsimp [joinedRadius] <;>
      nlinarith [mul_nonneg hy.1 (show 0 ≤ 3-2*smoothAbs (cos t) by linarith),
        mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ 3-2*smoothAbs (cos t) by linarith)]
  obtain ⟨K,fixK,actK⟩ := P.exists_isotopy_circle_to_radial 0 3 (by norm_num) joinedRadius
    joined_smooth (fun t ↦ by simp [joinedRadius]) (fun t ↦ mul_pos (by norm_num) (smoothAbs_bounds _ (abs_cos_le_one t)).1)
    (fun t ↦ by dsimp [joinedRadius]; linarith [(smoothAbs_bounds _ (abs_cos_le_one t)).2.2.1])
    jm op (fun t y hy ↦ inside ⟨_,jm t y hy,rfl⟩)
  let J := A.trans B
  have act (z : ℂ) (hz : z = -1 ∨ z = 1) (t : ℝ) : J.forward (1,P.chart (circleMap z (1/4) t)) =
      P.chart (circleMap z (splitRadius z t) t) := by
    let ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    change B.forward (1,A.forward (1,_)) = _
    rcases hz with rfl | rfl
    · rw [actA]
      apply fixB 1 ht
      intro bad
      have hit := mem_sweep (-1) t ht
      simp only [radiusAt,one_mul,add_sub_cancel] at hit
      exact disjoint_left.mp away (lV ⟨_,hit,rfl⟩) bad.2
    · have hit := mem_sweep 1 t (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      simp only [radiusAt,zero_mul,add_zero] at hit
      rw [fixA 1 ht _ (fun bad ↦ disjoint_left.mp away bad.2 (rW ⟨_,hit,rfl⟩)),actB]
  refine ⟨J,K,fun v hv x hx ↦ ⟨?_,fixK v hv x hx⟩,?_⟩
  · change B.forward (v,A.forward (v,x)) = x
    rw [fixA v hv _ (fun h ↦ hx h.1),fixB v hv _ (fun h ↦ hx h.1)]
  · dsimp only
    intro x outside
    rw [funext (act (-1) (.inl rfl)),funext (act 1 (.inr rfl)),funext actK]
    have far {z : ℂ} (h : z ∈ pantsDomain) (eq : P.chart z = x) : 1/2 ≤ ‖z‖ := by
      by_contra! small
      exact outside ⟨z,⟨h,by simpa using small⟩,eq⟩
    have toOuter (z : ℂ) (hz : z = -1 ∨ z = 1) (t : ℝ)
        (eq : P.chart (circleMap z (splitRadius z t) t) = x) :
        ∃ u, P.chart (circleMap 0 (joinedRadius u) u) = x := by
      let p := circleMap z (splitRadius z t) t
      have low := (split_bounds z t).1
      have hf := far (split_mem hz (by linarith : 1/4 ≤ splitRadius z t) (split_bounds z t).2 t) eq
      have mem := (split_exterior z p hf).mp ⟨t,rfl⟩
      have target : p ∈ Metric.sphere (-1) 1 ∪ Metric.sphere 1 1 :=
        hz.elim (fun e ↦ .inl (e ▸ mem)) (fun e ↦ .inr (e ▸ mem))
      obtain ⟨u,hu⟩ := (joined_exterior p hf).mpr target
      exact ⟨u,(congrArg P.chart hu).trans eq⟩
    constructor
    · rintro (⟨t,ht⟩|⟨t,ht⟩)
      · exact toOuter _ (.inl rfl) t ht
      · exact toOuter _ (.inr rfl) t ht
    · rintro ⟨u,eq⟩
      let p := circleMap 0 (joinedRadius u) u
      have hp := jm u 1 ⟨zero_le_one,le_rfl⟩
      simp only [one_mul,add_sub_cancel] at hp
      have hf := far hp eq
      obtain left | right := (joined_exterior p hf).mp ⟨u,rfl⟩
      · obtain ⟨t,ht⟩ := (split_exterior _ p hf).mpr left
        exact .inl ⟨t,(congrArg P.chart ht).trans eq⟩
      · obtain ⟨t,ht⟩ := (split_exterior _ p hf).mpr right
        exact .inr ⟨t,(congrArg P.chart ht).trans eq⟩

end
end Turaev94.KirbyCalculus.EmbeddedPants
