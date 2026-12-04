/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.FeatureStability
public import Turaev94.RibbonGraphs.Completeness.SliceRanks
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Card

/-!
# Ordinarily intersecting strands in a moving horizontal cut

Inside a compact parameter chart the regular intersections with a moving cut
continue simultaneously. If the separating abscissa meets only tracked branches,
the number of strands on its left is locally constant. The cut can pass through
a crossing outside this chart.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Filter Set
open scoped Topology ContDiff

noncomputable section

variable {k l : ℕ} (I : AmbientIsotopy) (G : RibbonSurface k l) (r : G.Strand)

/-- In a compact chart whose cut intersections at time `τ` are regular and
interior, the nearby fibers are exactly their distinct smooth continuations. -/
theorem exists_regular_cut_branches {cut : ℝ → ℝ} {τ : ℝ} (hc : ContDiffAt ℝ ∞ cut τ)
    (K : Set ℝ) (hK : IsCompact K)
    (regular : ∀ p ∈ K, I.movingHeight G r (τ,p) = cut τ →
      p ∈ interior K ∧ strandDeriv (I.movingHeight G r) (τ,p) ≠ 0) :
    let A := {p ∈ K | I.movingHeight G r (τ,p) = cut τ}
    A.Finite ∧ ∃ w : A → ℝ → ℝ, (∀ p, w p τ = p.val ∧ ContDiffAt ℝ ∞ (w p) τ ∧
        ∀ᶠ x in 𝓝 (τ,p.val), I.movingHeight G r x = cut x.1 ↔ w p x.1 = x.2) ∧
      ∀ᶠ t in 𝓝 τ, Function.Injective (fun p ↦ w p t) ∧
        range (fun p ↦ w p t) = {p ∈ K | I.movingHeight G r (t,p) = cut t} := by
  classical
  let H := I.movingHeight G r
  let A := {p ∈ K | H (τ,p) = cut τ}
  have cont := (I.contDiff_movingHeight G r).continuous
  have compact : IsCompact A := hK.inter_right
    (isClosed_eq (cont.comp (continuous_const.prodMk continuous_id)) continuous_const)
  have chooseBranch (p : A) := I.exists_regular_cut_branch G r hc p.property.2
    (regular _ p.property.1 p.property.2).2
  choose w init smooth stays unique using chooseBranch
  have fin : A.Finite := compact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr (by
    intro p hp
    let j : A := ⟨p,hp⟩
    have c : ContinuousAt (fun z : ℝ ↦ (τ,z)) p := (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨V, sub, op, mem⟩ := mem_nhds_iff.mp (c (unique j))
    refine ⟨V,op,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem,hp⟩)⟩
    rintro q ⟨hq,hin⟩
    exact ((sub hq).mp hin.2).symm.trans (init j)))
  let := fin.fintype
  let U := {x : ℝ × ℝ | H x = cut x.1 → ∃ j : A, w j x.1 = x.2}
  have near (p : ℝ) (hp : p ∈ K) : U ∈ 𝓝 (τ,p) := by
    by_cases he : H (τ,p) = cut τ
    · let j : A := ⟨p,hp,he⟩
      filter_upwards [unique j] with x hx
      exact fun h ↦ ⟨j, hx.mp h⟩
    · have ca : ContinuousAt (fun x : ℝ × ℝ ↦ cut x.1) (τ,p) := hc.continuousAt.comp continuousAt_fst
      apply Filter.mem_of_superset ((cont.continuousAt.sub ca).eventually_ne (sub_ne_zero.mpr he))
      exact fun _ h h' ↦ (h (sub_eq_zero.mpr h')).elim
  obtain ⟨V,B,hV,_,hτ,hB,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := τ)) hK
    isOpen_interior (s := {τ}) (n := interior U) (by
      rintro ⟨t,p⟩ ⟨rfl : t = τ,hp⟩
      exact mem_interior_iff_mem_nhds.mpr (near p hp))
  have inside : ∀ᶠ t in 𝓝 τ, ∀ p : A, w p t ∈ K ∧ H (t,w p t) = cut t := by
    apply eventually_all.mpr
    intro p
    have h := (regular _ p.property.1 p.property.2).1
    have nb : K ∈ 𝓝 (w p τ) := init p ▸ mem_interior_iff_mem_nhds.mp h
    filter_upwards [(smooth p).continuousAt nb, stays p] with t ht he using ⟨ht, he.1⟩
  have inj : ∀ᶠ t in 𝓝 τ, Function.Injective (fun p ↦ w p t) := by
    have sep : ∀ᶠ t in 𝓝 τ, ∀ p q : A, p ≠ q → w p t ≠ w q t := by
      apply eventually_all.mpr
      intro p
      apply eventually_all.mpr
      intro q
      by_cases h : p = q
      · exact Eventually.of_forall fun _ ne ↦ (ne h).elim
      have ne : w p τ ≠ w q τ := by simpa only [init] using (fun he ↦ h (Subtype.ext he))
      exact (((smooth p).continuousAt.sub (smooth q).continuousAt).eventually_ne (sub_ne_zero.mpr ne)).mono
        fun _ e _ ↦ sub_ne_zero.mp e
    exact sep.mono fun _ h p q eq ↦ by_contra fun ne ↦ h p q ne eq
  refine ⟨fin, w, fun p ↦ ⟨init p, smooth p, unique p⟩, ?_⟩
  filter_upwards [inj, inside, hV.mem_nhds (hτ (mem_singleton _))] with t hi h ht
  refine ⟨hi, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h p
  · rintro p ⟨hp,he⟩
    exact (interior_subset (sub ⟨ht,hB hp⟩) : (t,p) ∈ U) he

/-- A compact regular chart contributes a locally constant number of ordinary strands
strictly to the left of a moving abscissa. A cut point on the separating line must
continue along that line, as happens for the marked branches of a crossing. -/
theorem eventually_ncard_left_cut_eq {cut edge : ℝ → ℝ} {τ : ℝ}
    (hc : ContDiffAt ℝ ∞ cut τ) (he : ContinuousAt edge τ) (K : Set ℝ) (hK : IsCompact K)
    (regular : ∀ p ∈ K, I.movingHeight G r (τ,p) = cut τ →
      p ∈ interior K ∧ strandDeriv (I.movingHeight G r) (τ,p) ≠ 0)
    (marked : ∀ p ∈ K, I.movingHeight G r (τ,p) = cut τ → (I.movingCore G r (τ,p)).1 = edge τ →
      ∃ v : ℝ → ℝ, v τ = p ∧ ContinuousAt v τ ∧
        ∀ᶠ t in 𝓝 τ, I.movingHeight G r (t,v t) = cut t ∧ (I.movingCore G r (t,v t)).1 = edge t) :
    let L (t : ℝ) := {p ∈ K | I.movingHeight G r (t,p) = cut t ∧ (I.movingCore G r (t,p)).1 < edge t}
    ∀ᶠ t in 𝓝 τ, (L t).ncard = (L τ).ncard := by
  classical
  let A := {p ∈ K | I.movingHeight G r (τ,p) = cut τ}
  let X (x : ℝ × ℝ) := (I.movingCore G r x).1
  let B := {p : A | X (τ,p.val) < edge τ}
  obtain ⟨finite, w, hw, fibers⟩ := I.exists_regular_cut_branches G r hc K hK regular
  let := finite.fintype
  have sides : ∀ᶠ t in 𝓝 τ, ∀ p : A, X (t,w p t) < edge t ↔ p ∈ B := by
    apply eventually_all.mpr
    intro p
    have c : ContinuousAt (fun t ↦ X (t,w p t)) τ :=
      (I.contDiff_movingCore G r).continuous.continuousAt.fst.comp (continuousAt_id.prodMk (hw p).2.1.continuousAt)
    rcases lt_trichotomy (X (τ,p.val)) (edge τ) with h | h | h
    · have nearby := c.eventually_lt he (by rwa [(hw p).1])
      exact nearby.mono fun _ hh ↦ iff_of_true hh h
    · obtain ⟨v,hv,cv,trace⟩ := marked _ p.property.1 p.property.2 h
      have pt : Tendsto (fun t ↦ (t,v t)) (𝓝 τ) (𝓝 (τ,p.val)) := hv ▸ continuousAt_id.prodMk cv
      filter_upwards [pt ((hw p).2.2),trace] with t uniq ht
      rw [uniq.mp ht.1]
      exact iff_of_false ht.2.not_lt h.not_lt
    · have nearby := he.eventually_lt c (by rwa [(hw p).1])
      exact nearby.mono fun _ hh ↦ iff_of_false hh.not_gt h.not_gt
  let L (t : ℝ) := {p ∈ K | I.movingHeight G r (t,p) = cut t ∧ X (t,p) < edge t}
  have eq : ∀ᶠ t in 𝓝 τ, (L t).ncard = B.ncard := by
    filter_upwards [sides, fibers] with t side hf
    obtain ⟨inj, range_eq⟩ := hf
    have img : (fun p ↦ w p t) '' B = L t := by
      apply Subset.antisymm
      · rintro _ ⟨p,hp,rfl⟩
        have mem := range_eq ▸ (mem_range_self p : w p t ∈ range (fun p ↦ w p t))
        exact ⟨mem.1,mem.2,(side p).mpr hp⟩
      · rintro x ⟨hx,hc,he⟩
        obtain ⟨p,rfl⟩ := range_eq.symm ▸ (show x ∈ {p ∈ K | I.movingHeight G r (t,p) = cut t} from ⟨hx,hc⟩)
        exact ⟨p,(side p).mp he,rfl⟩
    rw [← img, inj.injOn.ncard_image]
  exact eq.mono fun _ h ↦ h.trans eq.self_of_nhds.symm

end

end Turaev94.RibbonGraphs.AmbientIsotopy

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- The number of ordinary strands in a geometric cut is the sum of the actual
parameter fiber cardinalities in the band and annulus charts. -/
theorem CutContext.length_eq_sum_ncard {z : ℝ} {R : Set ℝ} (L : CutContext G z R) :
    L.points.length = ∑ r : G.surface.Strand,
      {p ∈ G.surface.coreDomain r | (G.surface.projectedCore r p).2 = z ∧
        (G.surface.projectedCore r p).1 ∈ R}.ncard := by
  classical
  let S := L.points.toFinset
  have nodup : L.points.Nodup := L.ordered.imp fun h e ↦ h.ne (congrArg (fun p ↦ (G.surface.location p).1) e)
  have sum := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
    (f := fun p : G.surface.CorePoint ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
  rw [← List.toFinset_card_of_nodup nodup, sum]
  apply Finset.sum_congr rfl
  intro r _
  let F := S.filter fun p ↦ p.1 = r
  let u (p : G.surface.CorePoint) := p.2.val
  have inj : InjOn u (F : Set G.surface.CorePoint) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj eq
    obtain rfl : i = r := (Finset.mem_filter.mp hi).2
    obtain rfl : j = i := (Finset.mem_filter.mp hj).2
    exact congrArg (Sigma.mk _) (Subtype.ext eq)
  have image : u '' (F : Set G.surface.CorePoint) =
      {p ∈ G.surface.coreDomain r | (G.surface.projectedCore r p).2 = z ∧
        (G.surface.projectedCore r p).1 ∈ R} := by
    ext p
    constructor
    · rintro ⟨⟨i,q⟩,hq,rfl⟩
      obtain ⟨mem, rfl : i = r⟩ := Finset.mem_filter.mp hq
      exact ⟨q.property,(L.complete _).mp (List.mem_toFinset.mp mem)⟩
    · rintro ⟨hp, hz, hx⟩
      let q : G.surface.CorePoint := ⟨r,p,hp⟩
      exact ⟨q,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((L.complete q).mpr ⟨hz,hx⟩),rfl⟩,rfl⟩
  rw [← image, inj.ncard_image, ncard_coe_finset]

end Turaev94.RibbonGraphs.StandardProjection

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Filter Set CategoryTheory StandardProjection
open scoped ContDiff Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (I : AmbientIsotopy) (G : ColoredRibbonSurface C s t)

/-- At a moving regular cut, the entire left context has locally constant length.
The compact parameter intervals avoid cut points at the band ends and annular seams.
Every branch coinciding with the horizontal separator is tracked there, permitting
the over- and under-branches of a transverse crossing on that separator. -/
theorem eventually_leftContext_length_eq {cut edge : ℝ → ℝ} {τ : ℝ}
    (hc : ContDiffAt ℝ ∞ cut τ) (he : ContinuousAt edge τ)
    (regular : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1, I.movingHeight G.surface r (τ,p) = cut τ →
      p ∈ Ioo 0 1 ∧ strandDeriv (I.movingHeight G.surface r) (τ,p) ≠ 0)
    (marked : ∀ r, ∀ p ∈ Icc (0 : ℝ) 1, I.movingHeight G.surface r (τ,p) = cut τ →
      (I.movingCore G.surface r (τ,p)).1 = edge τ →
      ∃ v : ℝ → ℝ, v τ = p ∧ ContinuousAt v τ ∧ ∀ᶠ t in 𝓝 τ,
        I.movingHeight G.surface r (t,v t) = cut t ∧ (I.movingCore G.surface r (t,v t)).1 = edge t)
    {hτ coll} (L : CutContext (I.timeSurface G τ hτ coll) (cut τ) (Iio (edge τ))) :
    ∀ᶠ t in 𝓝 τ, ∀ (ht : t ∈ Icc 0 1) (hcoll : (I.atTime t ht).Collared)
      (M : CutContext (I.timeSurface G t ht hcoll) (cut t) (Iio (edge t))),
      M.points.length = L.points.length := by
  classical
  let F (r : G.surface.Strand) (t : ℝ) := {p ∈ Icc (0 : ℝ) 1 | I.movingHeight G.surface r (t,p) = cut t ∧
    (I.movingCore G.surface r (t,p)).1 < edge t}
  have counts : ∀ᶠ t in 𝓝 τ, ∀ r, (F r t).ncard = (F r τ).ncard := by
    apply eventually_all.mpr
    intro r
    exact I.eventually_ncard_left_cut_eq G.surface r hc he _ isCompact_Icc
      (fun p hp h ↦ ⟨interior_Icc (α := ℝ) ▸ (regular r p hp h).1,(regular r p hp h).2⟩) (marked r)
  have ends : ∀ᶠ t in 𝓝 τ, ∀ r, I.movingHeight G.surface r (t,1) ≠ cut t := by
    apply eventually_all.mpr
    intro r
    have ne : I.movingHeight G.surface r (τ,1) ≠ cut τ :=
      fun h ↦ (regular r 1 ⟨zero_le_one,le_rfl⟩ h).1.2.false
    have cont := (I.contDiff_movingHeight G.surface r).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
    exact ((cont.continuousAt.sub hc.continuousAt).eventually_ne (sub_ne_zero.mpr ne)).mono
      fun _ h ↦ sub_ne_zero.mp h
  have convertCut (t : ℝ) (ht hcoll) (M : CutContext (I.timeSurface G t ht hcoll) (cut t) (Iio (edge t)))
      (hend : ∀ r, I.movingHeight G.surface r (t,1) ≠ cut t) :
      M.points.length = ∑ r, (F r t).ncard := by
    rw [M.length_eq_sum_ncard]
    apply Finset.sum_congr rfl
    intro r _
    have loc (p : ℝ) : (I.timeSurface G t ht hcoll).surface.projectedCore r p =
        picture (I.movingCore G.surface r (t,p)) := by
      cases r <;> exact congrArg picture (I.atTime_endpoint t ht _)
    apply congrArg Set.ncard
    ext p
    simp only [mem_ofPred_eq, loc]
    cases r with
    | inl b => rfl
    | inr a =>
      change (p ∈ Ico (0 : ℝ) 1 ∧ _) ↔ (p ∈ Icc (0 : ℝ) 1 ∧ _)
      refine ⟨fun ⟨hp, h⟩ ↦ ⟨⟨hp.1,hp.2.le⟩,h⟩, fun ⟨hp,h⟩ ↦ ⟨⟨hp.1,hp.2.lt_of_ne ?_⟩,h⟩⟩
      rintro rfl
      exact hend (.inr a) h.1
  filter_upwards [counts,ends] with t hc' hend ht hcoll M
  rw [convertCut t ht hcoll M hend, convertCut τ hτ coll L ends.self_of_nhds]
  exact Finset.sum_congr rfl (fun r _ ↦ hc' r)

end Turaev94.RibbonGraphs.AmbientIsotopy
