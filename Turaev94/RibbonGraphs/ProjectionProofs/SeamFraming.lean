/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BlackboardStability
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Blackboard framing along coupon attachments

The local defining function of a smooth seam has a common tangent plane on
both incident pieces. Their shared orientation makes positivity of the picture
Jacobian pass from the coupon to the band. Compactness gives a whole strip
along the attached base, including the two ends of its width interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter
open scoped ContDiff Topology

private theorem volume_mul_covector (A : Space →L[ℝ] ℝ) (a b v w : Space)
    (ha : A a = 0) (hb : A b = 0) :
    A v * orientedVolume a b w = A w * orientedVolume a b v := by
  have decomp (u : Space) : A u = u.1 * A (1,0,0) + u.2.1 * A (0,1,0) + u.2.2 * A (0,0,1) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_add]
    exact congrArg A (by ext <;> simp)
  rw [decomp] at ha hb
  rw [decomp v, decomp w]
  dsimp only [orientedVolume]
  linear_combination (norm := (simp only [orientedVolume]; ring))
    orientedVolume v b w * ha + orientedVolume a v w * hb

private theorem volume_pos_of_common_plane {A : Space →L[ℝ] ℝ} (hA : A ≠ 0)
    {a b c d v n : Space} (ha : A a = 0) (hb : A b = 0) (hc : A c = 0) (hd : A d = 0)
    (hab : 0 < orientedVolume a b v) (hcd : 0 < orientedVolume c d v)
    (hn : 0 < orientedVolume c d n) : 0 < orientedVolume a b n := by
  have hv : A v ≠ 0 := by
    intro he
    apply hA
    apply ContinuousLinearMap.ext
    intro w
    have hw := volume_mul_covector A a b v w ha hb
    rw [he,zero_mul] at hw
    exact (mul_eq_zero.mp hw.symm).resolve_right hab.ne'
  have heq : A v * (orientedVolume a b n * orientedVolume c d v -
      orientedVolume c d n * orientedVolume a b v) = 0 := by
    linear_combination orientedVolume c d v * volume_mul_covector A a b v n ha hb -
      orientedVolume a b v * volume_mul_covector A c d v n hc hd
  have prod := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hv)
  exact pos_of_mul_pos_left (prod ▸ mul_pos hn hab) hcd.le

private theorem patch_tangent_in_level {P : SmoothPatch} {p : ℝ × ℝ} (hp : p ∈ unitSquare)
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (zero : ∀ᶠ u in 𝓝[unitSquare] p, g (P.param u) = 0) (v : ℝ × ℝ) :
    fderiv ℝ g (P.param p) (fderiv ℝ P.param p v) = 0 := by
  have df := (hg.differentiable (by decide) _).hasFDerivAt.comp p
    (P.smooth.differentiable (by decide) p).hasFDerivAt
  have ud : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have heq : g ∘ P.param =ᶠ[𝓝[unitSquare] p] fun _ ↦ (0 : ℝ) := zero
  have hd := heq.fderivWithin_eq_of_mem (𝕜 := ℝ) hp
  rw [df.hasFDerivWithinAt.fderivWithin (ud p hp), (hasFDerivWithinAt_const (s := unitSquare) (c := (0 : ℝ)) p).fderivWithin (ud p hp)] at hd
  exact DFunLike.congr_fun hd v

private theorem jacobian_pos_of_seam {k l : ℕ} (G : RibbonSurface k l)
    (b : Fin G.bands) (q : Fin G.coupons) {p r : ℝ × ℝ} (hp : p ∈ unitSquare)
    (hr : r ∈ unitSquare) (same : (G.coupon q).param r = (G.band b).param p)
    (black : (G.coupon q).IsBlackboard) : 0 < projectedJacobian (G.band b).param p := by
  let B := (G.band b).toSmoothPatch
  let Q := (G.coupon q).toSmoothPatch
  let x := B.param p
  have hB : B.support ⊆ G.support := fun _ hx ↦ Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hx⟩))
  have hQ : Q.support ⊆ G.support := fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨q,hx⟩)
  obtain ⟨U,g,hU,hx,hg,dg,level⟩ := G.smooth_seams x (hB ⟨p,hp,rfl⟩)
  let A := fderiv ℝ g x
  have kills (P : SmoothPatch) (u : ℝ × ℝ) (hu : u ∈ unitSquare) (at_x : P.param u = x)
      (sub : P.support ⊆ G.support) (v : ℝ × ℝ) : A (fderiv ℝ P.param u v) = 0 := by
    change fderiv ℝ g x _ = _
    rw [← at_x]
    apply patch_tangent_in_level hu hg
    have near : ∀ᶠ a in 𝓝 u, P.param a ∈ U := P.smooth.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (at_x ▸ hx))
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha hmem
    exact level _ ⟨ha,sub ⟨a,hmem,rfl⟩⟩
  obtain ⟨v, _, band, _, coupon, _⟩ := G.orientation
  have orientQ := coupon q r hr
  rw [same] at orientQ
  rw [projectedJacobian,pictureArea_eq_orientedVolume]
  exact volume_pos_of_common_plane dg (kills B p hp rfl hB _) (kills B p hp rfl hB _)
    (kills Q r hr same hQ _) (kills Q r hr same hQ _) (band b p hp) orientQ
    ((Q.isBlackboard_iff_positivelyOriented.mp black) r hr)

private theorem eventually_band_jacobian_pos_at_base (B : Band) (e : Base)
    (base : ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian B.param (u,e.coordinate)) :
    ∀ᶠ t in 𝓝 e.coordinate, ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian B.param (u,t) := by
  have cont : Continuous (fun p : ℝ × ℝ ↦ projectedJacobian B.param (p.2,p.1)) :=
    (continuous_projectedJacobian (f := fun _ : ℝ ↦ B.param) (B.smooth.comp contDiff_snd)).comp
      ((continuous_const (y := (0 : ℝ))).prodMk (continuous_snd.prodMk continuous_fst))
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun u hu ↦
    cont.continuousAt.eventually (lt_mem_nhds (base u hu))

/-- Blackboard framing on the coupon implies positive picture Jacobian across the
entire width of an incident band sufficiently close to the attachment. -/
theorem RibbonSurface.eventually_band_jacobian_pos_of_coupon {k l : ℕ} (G : RibbonSurface k l)
    {b : Fin G.bands} {e side : Base} {q : Fin G.coupons} {i : Fin (G.arity q side)}
    (attached : G.ends (b,e) = .coupon q side i) (black : (G.coupon q).IsBlackboard) :
    ∀ᶠ t in 𝓝 e.coordinate, ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian (G.band b).param (u,t) := by
  let B := (G.band b).toSmoothPatch
  apply eventually_band_jacobian_pos_at_base
  intro u hu
  have base : B.param (u,e.coordinate) ∈ B.base e := ⟨u,hu,rfl⟩
  obtain ⟨r,hr,he⟩ := ((G.band_coupon b q _).mpr ⟨e,side,i,attached,base⟩).2
  exact jacobian_pos_of_seam G b q ⟨hu,by cases e <;> norm_num [Base.coordinate]⟩ hr he black

/-- On the free ends, the product collars and their prescribed orientation supply
the same positive framing without any condition on the rest of the band. -/
theorem RibbonSurface.eventually_band_jacobian_pos_of_free {k l : ℕ} (G : RibbonSurface k l)
    {b : Fin G.bands} {e : Base}
    (free : (∃ i, G.ends (b,e) = .input i) ∨ ∃ j, G.ends (b,e) = .output j) :
    ∀ᶠ t in 𝓝 e.coordinate, ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian (G.band b).param (u,t) := by
  apply eventually_band_jacobian_pos_at_base
  intro u hu
  let B := G.band b
  let p := (u,e.coordinate)
  let x := B.param p
  have hp : p ∈ unitSquare := ⟨hu,by cases e <;> norm_num [p,Base.coordinate]⟩
  have hB : B.support ⊆ G.support := fun _ hx ↦ Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hx⟩))
  have base : x ∈ (G.band b).base e := ⟨u,hu,rfl⟩
  have hz : x.2.2 = 0 ∨ x.2.2 = 1 := by
    rw [G.base_eq] at base
    rcases free with ⟨i,hi⟩ | ⟨j,hj⟩
    · rw [hi] at base
      exact Or.inl base.2.2
    · rw [hj] at base
      exact Or.inr base.2.2
  obtain ⟨δ,hδ,_,lo,hi⟩ := G.collars
  have hc := B.smooth.continuous.snd.snd.continuousAt (x := p)
  have depth : ∀ᶠ a in 𝓝[unitSquare] p, (B.param a).2.1 = 0 := by
    rcases hz with bot | top
    · have near := hc.eventually_lt continuousAt_const (bot.trans_lt hδ)
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha h
      have mem := hB ⟨a,h,rfl⟩
      obtain ⟨_,slot⟩ := (lo _ ⟨(G.in_slab _ mem).1,ha.le⟩).mp mem
      exact slot.2.1
    · have near := continuousAt_const.eventually_lt hc (show 1-δ < x.2.2 by rw [top]; linarith)
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha h
      have mem := hB ⟨a,h,rfl⟩
      obtain ⟨_,slot⟩ := (hi _ ⟨ha.le,(G.in_slab _ mem).2⟩).mp mem
      exact slot.2.1
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have kills (w : ℝ × ℝ) : A (fderiv ℝ B.param p w) = 0 := by
    have hg : ContDiff ℝ ∞ A := A.contDiff
    have he := patch_tangent_in_level (P := B.toSmoothPatch) hp hg depth w
    rwa [A.fderiv] at he
  have ne : A ≠ 0 := fun h ↦ one_ne_zero (DFunLike.congr_fun h (0,1,0))
  obtain ⟨v,_,band,_,_,orient⟩ := G.orientation
  rw [projectedJacobian,pictureArea_eq_orientedVolume]
  exact volume_pos_of_common_plane ne (kills _) (kills _) (c := (1,0,0)) (d := (0,0,1))
    rfl rfl (band b p hp) (orient x (hB ⟨p,hp,rfl⟩) hz) (by norm_num [orientedVolume])

/-- With blackboard coupons, every band has a positively framed strip at each end. -/
theorem RibbonSurface.eventually_band_jacobian_pos_at_ends {k l : ℕ} (G : RibbonSurface k l)
    (black : ∀ q, (G.coupon q).IsBlackboard) (b : Fin G.bands) (e : Base) :
    ∀ᶠ t in 𝓝 e.coordinate, ∀ u ∈ Icc (0 : ℝ) 1, 0 < projectedJacobian (G.band b).param (u,t) := by
  cases h : G.ends (b,e) with
  | input i => exact G.eventually_band_jacobian_pos_of_free (Or.inl ⟨i,h⟩)
  | output j => exact G.eventually_band_jacobian_pos_of_free (Or.inr ⟨j,h⟩)
  | coupon q side i => exact G.eventually_band_jacobian_pos_of_coupon h (black q)

end Turaev94.RibbonGraphs
