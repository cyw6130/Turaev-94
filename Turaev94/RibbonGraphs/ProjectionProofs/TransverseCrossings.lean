/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseParameters
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Finiteness of the crossings of a standard projection

Transversality isolates a pair of distinct branches in the product of their parameter
intervals. Near the diagonal, immersion gives an injective projected arc. This argument
also applies across the angular seam of an annulus. Compactness then gives finiteness
before any choice of singular heights.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Filter Set CategoryTheory
open scoped ContDiff Topology

private theorem exists_injOn_of_regular {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) {u : ℝ}
    (hv : deriv c u ≠ 0) : ∃ U ∈ 𝓝 u, InjOn c U := by
  have one {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : deriv f u ≠ 0) :
      ∃ U ∈ 𝓝 u, InjOn f U := by
    have h := (hf.hasStrictDerivAt (x := u) (by decide)).hasStrictFDerivAt_equiv hd
    exact ⟨_, (h.toOpenPartialHomeomorph f).open_source.mem_nhds
      h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph f).injOn⟩
  have d := ((hc.fst.differentiable (by decide) u).hasDerivAt.prodMk
    (hc.snd.differentiable (by decide) u).hasDerivAt).deriv
  by_cases hx : deriv (fun t ↦ (c t).1) u = 0
  · have hz : deriv (fun t ↦ (c t).2) u ≠ 0 := fun h ↦ hv (d.trans (Prod.ext hx h))
    obtain ⟨U, hU, hi⟩ := one hc.snd hz
    exact ⟨U, hU, fun _ ha _ hb he ↦ hi ha hb (congrArg Prod.snd he)⟩
  · obtain ⟨U, hU, hi⟩ := one hc.fst hx
    exact ⟨U, hU, fun _ ha _ hb he ↦ hi ha hb (congrArg Prod.fst he)⟩

/-- A coincidence of two transverse smooth plane arcs is isolated in parameter space. -/
theorem eventually_eq_of_transverse {c d : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) {u v : ℝ} (he : c u = d v)
    (ht : pictureArea (deriv c u) (deriv d v) ≠ 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (u, v), c w.1 = d w.2 → w = (u, v) := by
  let F (w : ℝ × ℝ) := c w.1 - d w.2
  have df := ((hc.hasStrictDerivAt (x := u) (by decide)).hasStrictFDerivAt.comp (f := Prod.fst)
    (u, v) hasStrictFDerivAt_fst).sub ((hd.hasStrictDerivAt (x := v) (by decide)).hasStrictFDerivAt.comp
      (f := Prod.snd) (u, v) hasStrictFDerivAt_snd)
  let L := fderiv ℝ F (u, v)
  have hL (w : ℝ × ℝ) : L w = w.1 • deriv c u - w.2 • deriv d v :=
    DFunLike.congr_fun df.hasFDerivAt.fderiv w
  have ker : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change L w = 0 at hw
    rw [hL] at hw
    have hx : w.1 * (deriv c u).1 - w.2 * (deriv d v).1 = 0 := congrArg Prod.fst hw
    have hz : w.1 * (deriv c u).2 - w.2 * (deriv d v).2 = 0 := congrArg Prod.snd hw
    apply Prod.ext
    · apply (mul_eq_zero.mp (show w.1 * pictureArea (deriv c u) (deriv d v) = 0 from ?_)).resolve_right ht
      unfold pictureArea
      linear_combination (deriv d v).2 * hx - (deriv d v).1 * hz
    · apply (mul_eq_zero.mp (show w.2 * pictureArea (deriv c u) (deriv d v) = 0 from ?_)).resolve_right ht
      unfold pictureArea
      linear_combination (deriv c u).2 * hx - (deriv c u).1 * hz
  let E := ContinuousLinearEquiv.ofBijective L ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have reg : HasStrictFDerivAt F (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (u, v) :=
    ((hc.comp contDiff_fst).sub (hd.comp contDiff_snd)).hasStrictFDerivAt (by decide)
  let e := reg.toOpenPartialHomeomorph F
  have hmem : (u, v) ∈ e.source := reg.mem_toOpenPartialHomeomorph_source
  filter_upwards [e.open_source.mem_nhds hmem] with w hw h
  exact e.injOn hw hmem ((sub_eq_zero.mpr h).trans (sub_eq_zero.mpr he).symm)

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} (D : StandardProjection G)

private abbrev ClosedParameter := Set.Icc (0 : ℝ) 1

private noncomputable def point (r : G.surface.Strand) (v : ClosedParameter) :=
  G.surface.corePointAt r v (G.surface.admissibleParameter_of_mem_Icc r v.property)

include D in
private theorem crossing_locally_unique (r s : G.surface.Strand) (u v : ClosedParameter) :
    ∀ᶠ w : ClosedParameter × ClosedParameter in 𝓝 (u,v),
      G.surface.Overcrossing (point r w.1) (point s w.2) → w = (u,v) := by
  let P := G.surface
  let p : P.CorePoint := point r u
  let q : P.CorePoint := point s v
  let coords (w : ClosedParameter × ClosedParameter) : ℝ × ℝ := (w.1.val, w.2.val)
  have cont : Continuous coords := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have loc (r : P.Strand) (t : ClosedParameter) :
      P.location (point (G := G) r t) = P.projectedCore r t := P.location_corePointAt ..
  have dep (r : P.Strand) (t : ClosedParameter) :
      P.depthCoord (point (G := G) r t) = (P.coreCurve r t).2.1 :=
    congrArg (fun a : Space ↦ a.2.1) (P.coreCurve_corePointAt ..)
  by_cases he : P.projectedCore r u = P.projectedCore s v
  · by_cases same : p = q
    · obtain rfl : r = s := congrArg Sigma.fst same
      obtain ⟨i, hi, ci, _⟩ := P.exists_coreParam_shift r u
        (P.admissibleParameter_of_mem_Icc r u.property)
      obtain ⟨j, hj, cj, _⟩ := P.exists_coreParam_shift r v
        (P.admissibleParameter_of_mem_Icc r v.property)
      have hi' : u.val + i = q.2.val := hi.trans (congrArg (fun a : P.CorePoint ↦ a.2.val) same)
      have hv : deriv (P.projectedCore r) q.2.val ≠ 0 := D.regular q
      obtain ⟨U, hU, hinj⟩ := exists_injOn_of_regular (P.contDiff_projectedCore r) hv
      have cu : Continuous (fun w : ClosedParameter × ClosedParameter ↦ w.1.val + i) :=
        (continuous_subtype_val.comp continuous_fst).add continuous_const
      have cv : Continuous (fun w : ClosedParameter × ClosedParameter ↦ w.2.val + j) :=
        (continuous_subtype_val.comp continuous_snd).add continuous_const
      filter_upwards [cu.continuousAt.preimage_mem_nhds (hi'.symm ▸ hU),
        cv.continuousAt.preimage_mem_nhds (hj.symm ▸ hU)] with w hw hw' h
      have picture_eq := (loc r w.1).symm.trans (h.1.trans (loc r w.2))
      have eq := hinj hw hw' ((congrArg picture (ci w.1)).trans
        (picture_eq.trans (congrArg picture (cj w.2)).symm))
      have eqSpace := (ci w.1).symm.trans ((congrArg (P.coreCurve r) eq).trans (cj w.2))
      exact (h.2.ne ((dep r w.1).trans ((congrArg (fun a : Space ↦ a.2.1) eqSpace).trans
        (dep r w.2).symm))).elim
    · have proj : P.location p = P.location q := (loc r u).trans (he.trans (loc s v).symm)
      have area : pictureArea (P.tangent p) (P.tangent q) ≠ 0 := by
        rcases lt_or_gt_of_ne (D.separated_depth p q same proj) with hl | hl
        · exact D.transverse p q ⟨proj, hl⟩
        · have ne := D.transverse q p ⟨proj.symm, hl⟩
          unfold pictureArea at ne ⊢
          intro h
          exact ne (by linear_combination -h)
      rw [show P.tangent p = deriv (P.projectedCore r) u from P.tangent_corePointAt ..,
        show P.tangent q = deriv (P.projectedCore s) v from P.tangent_corePointAt ..] at area
      have near := eventually_eq_of_transverse (P.contDiff_projectedCore r)
        (P.contDiff_projectedCore s) he area
      filter_upwards [cont.continuousAt.eventually near] with w hw h
      have eq := hw ((loc r w.1).symm.trans (h.1.trans (loc s w.2)))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  · have near := (isOpen_ne_fun ((P.contDiff_projectedCore r).continuous.comp continuous_fst)
      ((P.contDiff_projectedCore s).continuous.comp continuous_snd)).mem_nhds (x := (u.val,v.val)) he
    filter_upwards [cont.continuousAt.eventually near] with w hw h
    exact (hw ((loc r w.1).symm.trans (h.1.trans (loc s w.2)))).elim

/-- Even prior to separating event heights, a standard projection has only finitely
many ordered over-under pairs on all its band and annular cores. -/
theorem finite_overcrossings (D : StandardProjection G) :
    {pq : G.surface.CorePoint × G.surface.CorePoint | G.surface.Overcrossing pq.1 pq.2}.Finite := by
  classical
  let pairs (r s : G.surface.Strand) := {w : ClosedParameter × ClosedParameter |
    G.surface.Overcrossing (point r w.1) (point s w.2)}
  have finite (r s : G.surface.Strand) : (pairs r s).Finite := by
    let U (v : ClosedParameter × ClosedParameter) := {w | w ∈ pairs r s → w = v}
    obtain ⟨T, _, cover⟩ := isCompact_univ.elim_nhds_subcover U
      (fun v _ ↦ D.crossing_locally_unique r s v.1 v.2)
    apply T.finite_toSet.subset
    intro w hw
    obtain ⟨v, hv, he⟩ := mem_iUnion₂.mp (cover (mem_univ w))
    exact he hw ▸ hv
  apply (finite_iUnion fun r : G.surface.Strand ↦ finite_iUnion fun s : G.surface.Strand ↦
    (finite r s).image (fun w ↦ (point (G := G) r w.1, point (G := G) s w.2))).subset
  rintro ⟨p,q⟩ h
  let u : ClosedParameter := ⟨p.2.val, G.surface.coreParam_mem_Icc p⟩
  let v : ClosedParameter := ⟨q.2.val, G.surface.coreParam_mem_Icc q⟩
  have hp : point (G := G) p.1 u = p := G.surface.corePointAt_self p
  have hq : point (G := G) q.1 v = q := G.surface.corePointAt_self q
  refine mem_iUnion₂.mpr ⟨p.1, q.1, (u,v), ?_, Prod.ext hp hq⟩
  change G.surface.Overcrossing (point p.1 u) (point q.1 v)
  rwa [hp, hq]

end StandardProjection

end Turaev94.RibbonGraphs
