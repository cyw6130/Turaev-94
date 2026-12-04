/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowTransport
import all Turaev94.KirbyCalculus.MovesProofs.LinkCoincidences
public import Turaev94.KirbyCalculus.MovesProofs.CoincidenceSigns
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import all Turaev94.KirbyCalculus.MovesProofs.CrossingHomotopy
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import all Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopySignature
import all Turaev94.KirbyCalculus.InvarianceProofs.LinkingCrossings
import all Turaev94.KirbyCalculus.InvarianceProofs.FramedRibbonNeighborhood
import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink

/-!
# Linking numbers of radial parallels in a twist window

The localized crossing integral computes the linking number of any pair
with a regular representative in its link homotopy class. This permits the
use of the actual radial parallels, including singular planar projections.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function Filter Topology MeasureTheory PlanarIntersection CrossingPaths
open scoped ContDiff

namespace PeriodicSpaceCurve

private noncomputable def radians (a : PeriodicSpaceCurve) (t : ℝ) := a.point (t/(2*π))

private theorem smooth_radians (a : PeriodicSpaceCurve) : ContDiff ℝ ∞ a.radians :=
  a.smooth.comp (contDiff_id.div_const _)

private theorem periodic_radians (a : PeriodicSpaceCurve) : Periodic a.radians (2*π) := by
  intro t
  simp [radians,add_div,two_pi_pos.ne',a.periodic _]

private theorem eventually_arcIntegral_regular {a b : PeriodicSpaceCurve} {S : Finset (Fin 2 → ℝ)}
    (h : a.RegularOvercrossings b S) (sep : Disjoint (range a.point) (range b.point)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r a.radians b.radians 0 (2*π) =
      -(∑ x ∈ S, if 0 < a.crossingArea b x then (1:ℝ) else -1) * ∫ y, density r y := by
  classical
  let T := 2*π
  have pos : 0 < T := two_pi_pos
  let e : (Fin 2 → ℝ) ≃ (Fin 2 → ℝ) := {
    toFun x i := T*x i
    invFun y i := y i/T
    left_inv x := funext fun i ↦ mul_div_cancel_left₀ (x i) pos.ne'
    right_inv y := funext fun i ↦ by dsimp; field_simp }
  let p := separation a.radians b.radians
  have inside (x : Fin 2 → ℝ) : e.symm x ∈ Icc 0 1 ↔ x ∈ box 0 T := by
    change ((∀ i, 0 ≤ x i / T) ∧ ∀ i, x i / T ≤ 1) ↔ ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 0+T)
    simp only [le_div_iff₀ pos,zero_mul,div_le_one pos,zero_add]
  have planar (x : Fin 2 → ℝ) : (p x).1 = 0 ↔ picture (a.radians (x 0)) = picture (b.radians (x 1)) := by
    constructor
    · intro hx
      exact Prod.ext (sub_eq_zero.mp (congrFun hx 0)) (sub_eq_zero.mp (congrFun hx 1))
    · intro he
      funext i
      fin_cases i
      · have hx := congrArg Prod.fst he
        exact sub_eq_zero.mpr hx
      · have hz := congrArg Prod.snd he
        exact sub_eq_zero.mpr hz
  have over (x : Fin 2 → ℝ) : a.Overcrossing b (e.symm x) ↔ 0 ≤ (p x).2 ∧ (p x).1 = 0 := by
    change (_ ∧ (a.radians (x 0)).2.1 < (b.radians (x 1)).2.1) ↔ _
    rw [planar]
    constructor
    · rintro ⟨he,lt⟩; exact ⟨sub_nonneg.mpr lt.le,he⟩
    · rintro ⟨le,he⟩
      refine ⟨he,lt_of_le_of_ne (sub_nonneg.mp le) (fun eq ↦ ?_)⟩
      have hx := congrArg Prod.fst he
      have hz := congrArg Prod.snd he
      have same : a.radians (x 0) = b.radians (x 1) := Prod.ext hx (Prod.ext eq hz)
      exact disjoint_left.mp sep (mem_range_self _) ⟨_,same.symm⟩
  have roots (x) : x ∈ S.map e.toEmbedding ↔ x ∈ box 0 T ∧ 0 ≤ (p x).2 ∧ (p x).1 = 0 := by
    rw [Finset.mem_map_equiv,h.mem_iff,inside,over]
  have derivative (a : PeriodicSpaceCurve) t :
      deriv a.radians t = T⁻¹ • deriv a.point (t/T) := by
    have d := (a.smooth.differentiable (by simp) (t/T)).hasDerivAt.scomp t ((hasDerivAt_id t).div_const T)
    change deriv (a.point ∘ fun x ↦ id x / T) t = _
    simpa only [one_div] using d.deriv
  have det (x) : (fderiv ℝ (Prod.fst ∘ p) x).det = -(T⁻¹)^2 * a.crossingArea b (e.symm x) := by
    rw [det_separation a.smooth_radians b.smooth_radians,derivative,derivative]
    simp only [crossingArea,deriv_picture,pictureArea,picture,Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
    dsimp only [e,Equiv.coe_fn_symm_mk]
    ring
  have neg : -(T⁻¹)^2 < 0 := neg_neg_of_pos (sq_pos_of_pos (inv_pos.mpr pos))
  have reg x (hx : x ∈ S.map e.toEmbedding) :
      x ∈ interior (box 0 T) ∧ 0 < (p x).2 ∧ (fderiv ℝ (Prod.fst ∘ p) x).det ≠ 0 := by
    have mem := Finset.mem_map_equiv.mp hx
    have c : Continuous e.symm := continuous_pi fun i ↦ (continuous_apply i).div_const _
    have near := c.continuousAt (mem_interior_iff_mem_nhds.mp (h.interior _ mem))
    refine ⟨mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset near fun y hy ↦ (inside y).mp hy),
      sub_pos.mpr (((h.mem_iff _).mp mem).2.2),det x ▸ mul_ne_zero neg.ne (h.transverse _ mem)⟩
  obtain ⟨ε,he,count⟩ := exists_radius_upperMass 0 T p (smooth_separation a.smooth_radians b.smooth_radians)
    (S.map e.toEmbedding) roots reg
  have coeff : (∑ x ∈ S.map e.toEmbedding, if 0 < (fderiv ℝ (Prod.fst ∘ p) x).det then (1:ℝ) else -1) =
      -(∑ x ∈ S, if 0 < a.crossingArea b x then (1:ℝ) else -1) := by
    rw [Finset.sum_map,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [det,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    rcases (h.transverse x hx).lt_or_gt with lt | gt
    · rw [ite_eq_left (mul_pos_of_neg_of_neg neg lt),ite_eq_right lt.not_gt,neg_neg]
    · rw [ite_eq_right (mul_neg_of_neg_of_pos neg gt).not_gt,ite_eq_left gt]
  have eq := eventually_integral_upperMass_eq_arcIntegral a.smooth_radians b.smooth_radians
    a.periodic_radians b.periodic_radians (fun u v e ↦ disjoint_left.mp sep (mem_range_self _) ⟨_,e.symm⟩) 0
  filter_upwards [eq,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with r hr hp small
  rw [← hr,count r hp (le_of_lt small),coeff]

private theorem HasLinkingNumber.eventually_arcIntegral {a b : PeriodicSpaceCurve} {n : ℤ}
    (link : a.HasLinkingNumber b n) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r a.radians b.radians 0 (2*π) = -(n:ℝ) * ∫ y, density r y := by
  obtain ⟨c,d,S,⟨F,G,apart⟩,reg,rfl⟩ := link
  let rescale (z : ℝ × ℝ) := (z.1,z.2/(2*π))
  have scale : ContDiff ℝ ∞ rescale := contDiff_fst.prodMk (contDiff_snd.div_const _)
  have per {a b : PeriodicSpaceCurve} (F : a.Homotopy b) (t s : ℝ) :
      F.point (rescale (t,s+2*π)) = F.point (rescale (t,s)) := by
    simp only [rescale,add_div,div_self two_pi_pos.ne',F.periodic t _]
  have eq := eventually_arcIntegral_eq_of_homotopy (F.smooth.comp scale).continuous (G.smooth.comp scale).continuous
    (fun t ↦ (F.smooth.comp scale).comp (contDiff_const.prodMk contDiff_id))
    (fun t ↦ (G.smooth.comp scale).comp (contDiff_const.prodMk contDiff_id)) (per F) (per G)
    (fun t ht u v e ↦ disjoint_left.mp (apart t ht) (mem_range_self _) ⟨_,e.symm⟩)
  have sep := apart 1 ⟨zero_le_one,le_rfl⟩
  simp only [F.finish,G.finish] at sep
  filter_upwards [eq,eventually_arcIntegral_regular reg sep] with r mv val
  simp only [comp_apply,rescale,F.start,G.start,F.finish,G.finish] at mv
  change arcIntegral r a.radians b.radians 0 (2*π) = arcIntegral r c.radians d.radians 0 (2*π) at mv
  rw [mv,val]
  push_cast
  rfl

end PeriodicSpaceCurve

/-- On a parametrized annulus around a regular diagram component, the localized
integral on its two boundary circles detects its absolute framing. -/
private theorem FramedLinkDiagram.hasLinkingNumber_iff_boundary_integral {m : ℕ} (L : FramedLinkDiagram m)
    (i : Fin m) (A : Annulus) (core : ∀ s, A.param (s,1/2) = L.curve i (2*π*s))
    {v w : Icc (0:ℝ) 1} (order : w < v) (n : ℤ) :
    (A.parallelCurve 1).HasLinkingNumber (A.parallelCurve 0) n ↔
      ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (A.radianCircle v) (A.radianCircle w) 0 (2*π) =
        -(n:ℝ) * ∫ y, density r y := by
  have move := (A.linkHomotopic_parallelCurves (show (0 : Icc (0:ℝ) 1) < 1 from zero_lt_one) order).swap
  refine ⟨fun link ↦ ((move.hasLinkingNumber_iff n).mp link).eventually_arcIntegral,fun measured ↦ ?_⟩
  obtain ⟨k,δ,pos,thin⟩ := L.exists_isotopy_to_twisted_strip i A core isOpen_univ (subset_univ _)
  obtain ⟨J,B,_,ends,chart⟩ := thin δ pos le_rfl
  let M : FramedLinkDiagram m := {L with framing := fun j ↦ L.writhe j + k}
  have frame : M.framing i - M.writhe i = k := by change L.writhe i + k - L.writhe i = _; omega
  have image (v : Icc (0:ℝ) 1) : (A.parallelCurve v).map J = B.parallelCurve v := by
    apply PeriodicSpaceCurve.ext
    funext s
    let t := toIcoMod zero_lt_one 0 s
    have ht : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _)
    have shift (D : Annulus) : D.param (t,v) = D.param (s,v) := (D.periodic _ v.property).sub_zsmul_eq _
    change J.forward (1,A.param (s,v)) = B.param (s,v)
    rw [← shift A,← shift B,ends _ ⟨ht,v.property⟩]
  have lk := M.hasLinkingNumber_transported_strip i B SpaceIsotopy.refl pos
    (fun p ↦ by rw [frame]; exact chart p) 1 0 zero_lt_one
  rw [← image,← image] at lk
  have known := ((PeriodicSpaceCurve.LinkHomotopic.map (Annulus.disjoint_parallelCurve (A := A)
    (show (1 : Icc (0:ℝ) 1) ≠ 0 from one_ne_zero)) J).hasLinkingNumber_iff _).mpr lk
  have compute := ((move.hasLinkingNumber_iff _).mp known).eventually_arcIntegral
  obtain ⟨r,first,second,hr⟩ := (compute.and (measured.and self_mem_nhdsWithin)).exists
  have same : M.framing i = n := by
    apply Int.cast_injective (α := ℝ)
    exact neg_inj.mp (mul_right_cancel₀ (integral_density_pos (show 0 < r from hr)).ne'
      (first.symm.trans second))
  exact same ▸ known

/-- The signed regular coincidences of the two radial parallels give the
change of absolute annular framing, including singular endpoint projections. -/
theorem FramedLinkDiagram.hasLinkingNumber_of_annular_coincidences {m : ℕ} (L : FramedLinkDiagram m)
    (i : Fin m) (A B : Annulus) (core : ∀ s, B.param (s,1/2) = L.curve i (2*π*s))
    (n : ℤ) (old : (A.parallelCurve 1).HasLinkingNumber (A.parallelCurve 0) n)
    (f g : ℝ × ℝ → Space) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun u ↦ f (t,u)) (2*π)) (pg : ∀ t, Periodic (fun u ↦ g (t,u)) (2*π))
    {v w : Icc (0:ℝ) 1} (order : w < v)
    (f₀ : ∀ u, f (0,u) = A.radianCircle v u) (g₀ : ∀ u, g (0,u) = A.radianCircle w u)
    (f₁ : ∀ u, f (1,u) = B.radianCircle v u) (g₁ : ∀ u, g (1,u) = B.radianCircle w u)
    {α : Type*} [Fintype α] (p : α → Fin 3 → ℝ) (inj : Injective p)
    (inside : ∀ k, p k 0 ∈ Ioo 0 1 ∧ ∀ j : Fin 2, p k j.succ ∈ Ico 0 (2*π))
    (roots : ∀ x, x 0 ∈ Icc (0:ℝ) 1 → (∀ j : Fin 2, x j.succ ∈ Ico 0 (2*π)) →
      (f (x 0,x 1) = g (x 0,x 2) ↔ x ∈ range p))
    (regular : ∀ k, (fderiv ℝ (homotopyDisplacement f g) (p k)).det ≠ 0) :
    (B.parallelCurve 1).HasLinkingNumber (B.parallelCurve 0)
      (n - ∑ k, if 0 < (fderiv ℝ (homotopyDisplacement f g) (p k)).det then (1:ℤ) else -1) := by
  apply (L.hasLinkingNumber_iff_boundary_integral i B core order _).mpr
  have eq := eventually_arcIntegral_sub_eq_sum_fiber hf hg pf pg p inj inside roots regular
  have before : ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (A.radianCircle v) (A.radianCircle w) 0 (2*π) =
      -(n:ℝ) * ∫ y, density r y := (((A.linkHomotopic_parallelCurves zero_lt_one order).swap.hasLinkingNumber_iff n).mp old).eventually_arcIntegral
  filter_upwards [eq,before] with r he hb
  rw [funext f₀,funext g₀,funext f₁,funext g₁,hb] at he
  push_cast
  linear_combination he

end Turaev94.KirbyCalculus
