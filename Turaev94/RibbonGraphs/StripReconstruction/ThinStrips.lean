/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.SimultaneousCuts

/-!
# Uniform planar subribbons in horizontal cut slabs

The transverse chart coordinate is the first coordinate on a band and the
second on an annulus. Compactness upgrades flattening near the core fiber to
flattening an entire subribbon in a slab of positive thickness. Both sizes
can be chosen uniformly over every internal cut and every piece. Periodicity
handles points near the upper end of the annular fundamental interval.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory StandardProjection
open scoped Topology

/-- Transverse parameter across a band or annulus in its own chart. -/
def RibbonSurface.widthCoordinate (G : RibbonSurface k l) : G.Strand → ℝ × ℝ → ℝ
  | .inl _ => Prod.fst
  | .inr _ => Prod.snd

/-- Compactness makes a neighborhood of the central width fiber uniform in width and height. -/
theorem exists_uniform_substrip_of_nhds {w h : ℝ × ℝ → ℝ} (cw : Continuous w) (ch : Continuous h)
    {S : Set (ℝ × ℝ)} {z : ℝ}
    (atCore : ∀ q ∈ unitSquare, w q = 1/2 → h q = z → S ∈ 𝓝[unitSquare] q) :
    ∃ δ > 0, ∀ q ∈ unitSquare, |w q-1/2| ≤ δ → |h q-z| ≤ δ → q ∈ S := by
  let K := closure (unitSquare \ S)
  have subset : K ⊆ unitSquare := closure_minimal sdiff_subset (isClosed_Icc.prod isClosed_Icc)
  have compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure subset
  let f (q : ℝ × ℝ) := max |w q-1/2| |h q-z|
  have cf : Continuous f := (cw.sub continuous_const).abs.max (ch.sub continuous_const).abs
  have pos (q) (hq : q ∈ K) : 0 < f q := by
    by_contra! le
    have h₁ := abs_nonpos_iff.mp ((le_max_left ..).trans le : |w q-1/2| ≤ 0)
    have h₂ := abs_nonpos_iff.mp ((le_max_right ..).trans le : |h q-z| ≤ 0)
    have good := eventually_nhdsWithin_iff.mp (atCore q (subset hq) (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂))
    exact (mem_closure_iff_frequently.mp hq) (good.mono fun _ hg bad ↦ bad.2 (hg bad.1))
  obtain ⟨r, hr, lower⟩ := compact.exists_forall_le' cf.continuousOn pos
  refine ⟨r/2, half_pos hr, fun q hq hw hh ↦ ?_⟩
  by_contra hout
  exact (half_lt_self hr).not_ge ((lower q (subset_closure ⟨hq,hout⟩)).trans (max_le hw hh))

namespace StandardProjection.SlicedProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- One boundary-fixing isotopy flattens all central subribbons, over slabs
of a common positive thickness about the internal cuts of the original slicing. -/
theorem exists_slicedLift_flat_on_subribbons (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (e : E.SlicedProjection),
      d.realization = e.realization ∧ d.readWord = e.readWord ∧
      ∃ δ > 0, ∀ (i : d.CutIndex) (r : G.surface.Strand) (q : ℝ × ℝ), q ∈ unitSquare →
        |G.surface.widthCoordinate r q - 1/2| ≤ δ →
        |((G.surface.strandPatch r).param q).2.2 - d.cutHeight i| ≤ δ →
        (b.isotopy.endpoint ((G.surface.strandPatch r).param q)).2.1 = 0 := by
  classical
  obtain ⟨b,E,e,hr,hw,ε,hε,flat⟩ := d.exists_slicedLift_flat_at_cutHeights
  let P := G.surface.strandPatch
  let S (r : G.surface.Strand) := {q | (b.isotopy.endpoint ((P r).param q)).2.1 = 0}
  have nearCore (i : d.CutIndex) (p : G.surface.CorePoint) (hp : (G.surface.location p).2 = d.cutHeight i) :
      S p.1 ∈ 𝓝 (G.surface.chartParameter p) :=
    mem_of_superset (Metric.closedBall_mem_nhds _ hε) (flat i p hp)
  have near (i : d.CutIndex) (r : G.surface.Strand) (q : ℝ × ℝ) (hq : q ∈ unitSquare)
      (w : G.surface.widthCoordinate r q = 1/2) (h : ((P r).param q).2.2 = d.cutHeight i) :
      S r ∈ 𝓝[unitSquare] q := by
    obtain ⟨x,y⟩ := q
    cases r with
    | inl j =>
      change x = 1/2 at w
      subst x
      let p : G.surface.CorePoint := ⟨.inl j,y,hq.2⟩
      exact mem_nhdsWithin_of_mem_nhds (nearCore i p h)
    | inr a =>
      change y = 1/2 at w
      subst y
      rcases hq.1.2.lt_or_eq with lt | eq
      · let p : G.surface.CorePoint := ⟨.inr a,x,hq.1.1,lt⟩
        exact mem_nhdsWithin_of_mem_nhds (nearCore i p h)
      · change x = 1 at eq
        subst x
        let p : G.surface.CorePoint := ⟨.inr a,0,le_rfl,zero_lt_one⟩
        have seam := ((G.surface.annulus a).periodic (1/2) (by norm_num)).eq
        have atZero : (G.surface.location p).2 = d.cutHeight i := (congrArg (fun u : Space ↦ u.2.2) seam).symm.trans h
        let shift (v : ℝ × ℝ) := (v.1-1,v.2)
        have cont : Continuous shift := (continuous_fst.sub continuous_const).prodMk continuous_snd
        have center : shift (1,1/2) = G.surface.chartParameter p := Prod.ext (sub_self _) rfl
        have lifted : shift ⁻¹' S (.inr a) ∈ 𝓝 ((1,1/2) : ℝ × ℝ) :=
          cont.continuousAt.preimage_mem_nhds (center.symm ▸ nearCore i p atZero)
        filter_upwards [mem_nhdsWithin_of_mem_nhds lifted, self_mem_nhdsWithin] with v hv vdom
        have same := ((G.surface.annulus a).periodic v.2 vdom.2).sub_eq v.1
        change (b.isotopy.endpoint ((G.surface.annulus a).param (v.1-1,v.2))).2.1 = 0 at hv
        rw [same] at hv
        exact hv
  let A := d.CutIndex × G.surface.Strand
  have widths (a : A) := exists_uniform_substrip_of_nhds
    (show Continuous (G.surface.widthCoordinate a.2) by cases a.2 <;> first | exact continuous_fst | exact continuous_snd)
    (continuous_snd.snd.comp (P a.2).smooth.continuous) (near a.1 a.2)
  choose radius pos good using widths
  obtain ⟨δ,hδ,lower⟩ := (Set.finite_range radius).isCompact.exists_forall_le' continuous_id.continuousOn
    (by rintro _ ⟨a,rfl⟩; exact pos a)
  refine ⟨b,E,e,hr,hw,δ,hδ,fun i r q hq w h ↦ ?_⟩
  have le := lower _ (mem_range_self (f := radius) (i,r))
  exact good (i,r) q hq (w.trans le) (h.trans le)

end StandardProjection.SlicedProjection

end Turaev94.RibbonGraphs
