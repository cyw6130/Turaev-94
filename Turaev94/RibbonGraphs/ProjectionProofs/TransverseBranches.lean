/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.TransverseShear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Transverse double points on regular height branches

A countable family of height charts covers all regular parameters of every core. The same
two shear coefficients therefore apply to all pairs and triples of such branches.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.DepthShear

open CategoryTheory Filter MeasureTheory Set
open scoped ContDiff Topology

/-- Countably many local inverses suffice to follow every regular parameter of a
smooth real height function. Their domains may overlap. -/
theorem exists_countable_height_charts {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∃ A : Set (ℝ → ℝ), A.Countable ∧ ∀ u, deriv h u ≠ 0 → ∃ f ∈ A,
      (∀ᶠ v in 𝓝 u, f (h v) = v) ∧ HasDerivAt f (deriv h u)⁻¹ (h u) := by
  classical
  let R := {u | deriv h u ≠ 0}
  have inv (u : ℝ) : ∃ f : ℝ → ℝ, u ∈ R → ∀ᶠ v in 𝓝 u, f (h v) = v := by
    by_cases hu : u ∈ R
    · have d := hh.hasStrictDerivAt (x := u) (by decide)
      exact ⟨d.localInverse h _ u hu, fun _ ↦ d.eventually_left_inverse hu⟩
    · exact ⟨id, fun h ↦ (hu h).elim⟩
  choose chart hchart using inv
  let U u := interior {v | chart u (h v) = v}
  have cover (u : ℝ) (hu : u ∈ R) : U u ∈ 𝓝[R] u :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hchart u hu)))
  obtain ⟨T, _, hc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin cover
  refine ⟨chart '' T, hc.image _, fun u hu ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp (hT hu)
  have left : ∀ᶠ w in 𝓝 u, chart v (h w) = w :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds huv) interior_subset
  exact ⟨chart v, mem_image_of_mem _ hv, left,
    ((hh.hasStrictDerivAt (by decide)).to_local_left_inverse hu left).hasDerivAt⟩

/-- Sheared projection of a parametrized space curve. -/
def project (a : ℝ × ℝ) (c : ℝ → Space) : ℝ → ℝ × ℝ :=
  fun u ↦ picture ((ambientIsotopy a).endpoint (c u))

theorem project_apply (a : ℝ × ℝ) (c : ℝ → Space) (u : ℝ) :
    project a c u = (abscissa a (c u).1 (c u).2.1 (c u).2.2, (c u).2.2) := by
  rw [project, endpoint_apply]
  rfl

private theorem hasDerivAt_project {c : ℝ → Space} {f : ℝ → ℝ} {u : ℝ}
    (hc : DifferentiableAt ℝ c u) (a : ℝ × ℝ)
    (left : ∀ᶠ v in 𝓝 u, f (c v).2.2 = v)
    (df : DifferentiableAt ℝ f (c u).2.2) :
    let z := fun v ↦ (c v).2.2
    let x := fun w ↦ abscissa a (c (f w)).1 (c (f w)).2.1 w
    HasDerivAt (project a c) (deriv x (z u) * deriv z u, deriv z u) u := by
  intro z x
  have he : f (z u) = u := left.self_of_nhds
  have d := (show DifferentiableAt ℝ c (f (z u)) from he.symm ▸ hc).comp (z u) df
  have dx : DifferentiableAt ℝ x (z u) :=
    d.fst.add (((differentiableAt_id.mul ((differentiableAt_const _).sub differentiableAt_id)).mul
      d.snd.fst).mul ((differentiableAt_const _).add ((differentiableAt_const _).mul d.snd.fst)))
  apply ((dx.hasDerivAt.comp u hc.snd.snd.hasDerivAt).prodMk hc.snd.snd.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [left] with v hv
  rw [project_apply]
  dsimp only [x, z, Function.comp_apply]
  rw [hv]

/-- For a countable family of smooth curves one common ambient shear gives transverse
crossings and excludes triple points wherever the participating depths are distinct
and the heights are regular. -/
theorem ae_regular_crossings {ι : Type*} [Countable ι] (c : ι → ℝ → Space)
    (hc : ∀ r, ContDiff ℝ ∞ (c r)) :
    ∀ᵐ a : ℝ × ℝ,
      (∀ r s u v, (c r u).2.2 ∈ Ioo (0 : ℝ) 1 →
        deriv (fun w ↦ (c r w).2.2) u ≠ 0 → deriv (fun w ↦ (c s w).2.2) v ≠ 0 →
        (c r u).2.1 ≠ (c s v).2.1 → project a (c r) u = project a (c s) v →
        pictureArea (deriv (project a (c r)) u) (deriv (project a (c s)) v) ≠ 0) ∧
      ∀ r s t u v w, (c r u).2.2 ∈ Ioo (0 : ℝ) 1 →
        deriv (fun n ↦ (c r n).2.2) u ≠ 0 → deriv (fun n ↦ (c s n).2.2) v ≠ 0 →
        deriv (fun n ↦ (c t n).2.2) w ≠ 0 → (c r u).2.1 ≠ (c s v).2.1 →
        (c r u).2.1 ≠ (c t w).2.1 → (c s v).2.1 ≠ (c t w).2.1 →
        project a (c r) u = project a (c s) v → project a (c r) u ≠ project a (c t) w := by
  classical
  let z r u := (c r u).2.2
  choose A hA cover using fun r ↦ exists_countable_height_charts (hc r).snd.snd
  let Atlas := (r : ι) × A r
  have (r : ι) : Countable (A r) := (hA r).to_subtype
  let x (i : Atlas) (w : ℝ) := (c i.1 (i.2.val w)).1
  let y (i : Atlas) (w : ℝ) := (c i.1 (i.2.val w)).2.1
  have choose_chart {r u} (hu : deriv (z r) u ≠ 0) : ∃ f : A r,
      (∀ᶠ v in 𝓝 u, f.val (z r v) = v) ∧ DifferentiableAt ℝ f.val (z r u) := by
    obtain ⟨f, hf, hl, hd⟩ := cover r u hu
    exact ⟨⟨f,hf⟩, hl, hd.differentiableAt⟩
  have branch {r u} (f : A r) (left : ∀ᶠ v in 𝓝 u, f.val (z r v) = v)
      (df : DifferentiableAt ℝ f.val (z r u)) :
      x ⟨r,f⟩ (z r u) = (c r u).1 ∧ y ⟨r,f⟩ (z r u) = (c r u).2.1 ∧
      DifferentiableAt ℝ (x ⟨r,f⟩) (z r u) ∧ DifferentiableAt ℝ (y ⟨r,f⟩) (z r u) := by
    have d := ((hc r).differentiable (by decide) _).comp (z r u) df
    exact ⟨congrArg (fun v ↦ (c r v).1) left.self_of_nhds,
      congrArg (fun v ↦ (c r v).2.1) left.self_of_nhds, d.fst, d.snd.fst⟩
  filter_upwards [ae_all_iff.mpr (fun i : Atlas ↦ ae_all_iff.mpr
    (fun j : Atlas ↦ ae_distinct_slopes (x i) (y i) (x j) (y j))),
    ae_all_iff.mpr (fun i : Atlas ↦ ae_all_iff.mpr (fun j : Atlas ↦ ae_all_iff.mpr
      (fun k : Atlas ↦ ae_no_triple (x i) (y i) (x j) (y j) (x k) (y k))))]
    with a pairs triples
  constructor
  · intro r s u v hz hr hs hne he
    obtain ⟨f, hl, hf⟩ := choose_chart hr
    obtain ⟨g, hm, hg⟩ := choose_chart hs
    obtain ⟨x₁,y₁,dx₁,dy₁⟩ := branch f hl hf
    obtain ⟨x₂,y₂,dx₂,dy₂⟩ := branch g hm hg
    have dr := (hasDerivAt_project ((hc r).differentiable (by decide) u) a hl hf).deriv
    have ds := (hasDerivAt_project ((hc s).differentiable (by decide) v) a hm hg).deriv
    rw [project_apply, project_apply] at he
    have height : z r u = z s v := (Prod.mk.inj he).2
    rw [← height] at x₂ y₂ dx₂ dy₂
    have ne := pairs ⟨r,f⟩ ⟨s,g⟩ (z r u) hz dx₁ dy₁ dx₂ dy₂ (by rwa [y₁,y₂])
      (by
        rw [x₁,y₁,x₂,y₂]
        exact (Prod.mk.inj he).1.trans (congrArg (abscissa a (c s v).1 (c s v).2.1) height.symm))
    rw [dr, ds]
    let slope (i : Atlas) w := deriv (fun n ↦ abscissa a (x i n) (y i n) n) w
    change (slope ⟨r,f⟩ (z r u) * deriv (z r) u) * deriv (z s) v -
      deriv (z r) u * (slope ⟨s,g⟩ (z s v) * deriv (z s) v) ≠ 0
    rw [← height]
    intro hzero
    apply (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (show slope ⟨r,f⟩ (z r u) ≠
      slope ⟨s,g⟩ (z r u) from ne)) hr) hs)
    linear_combination hzero
  · intro r s t u v w hz hr hs ht h₁ h₂ h₃ he hej
    obtain ⟨f, hl, hf⟩ := choose_chart hr
    obtain ⟨g, hm, hg⟩ := choose_chart hs
    obtain ⟨k, hk, hdk⟩ := choose_chart ht
    obtain ⟨x₁,y₁,dx₁,dy₁⟩ := branch f hl hf
    obtain ⟨x₂,y₂,dx₂,dy₂⟩ := branch g hm hg
    obtain ⟨x₃,y₃,dx₃,dy₃⟩ := branch k hk hdk
    rw [project_apply, project_apply] at he hej
    have h₂z : z r u = z s v := (Prod.mk.inj he).2
    have h₃z : z r u = z t w := (Prod.mk.inj hej).2
    rw [← h₂z] at x₂ y₂ dx₂ dy₂
    rw [← h₃z] at x₃ y₃ dx₃ dy₃
    apply triples ⟨r,f⟩ ⟨s,g⟩ ⟨t,k⟩ (z r u) hz dx₁ dy₁ dx₂ dy₂ dx₃ dy₃
      (by rwa [y₁,y₂]) (by rwa [y₁,y₃]) (by rwa [y₂,y₃])
    · rw [x₁,y₁,x₂,y₂]
      exact (congrArg Prod.fst he).trans (congrArg (abscissa a (c s v).1 (c s v).2.1) h₂z.symm)
    · rw [x₁,y₁,x₃,y₃]
      exact (congrArg Prod.fst hej).trans (congrArg (abscissa a (c t w).1 (c t w).2.1) h₃z.symm)

end Turaev94.RibbonGraphs.DepthShear
