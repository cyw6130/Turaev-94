/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CouponContacts
public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection

/-!
# Ambient perturbations away from the protected columns

Full-measure parameter conditions hold along arbitrarily small points of a
single ray. This allows the one-parameter ambient extension theorem to realize
a generic perturbation, simultaneously preserving all previously blackboard
pieces. A diffeomorphism fixed on each coupon column preserves exact contacts.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory MeasureTheory
open scoped ContDiff Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

private theorem exists_ray {P : (ℝ × ℝ) → Prop} (h : ∀ᵐ a, P a) :
    ∃ v : ℝ × ℝ, ∀ n : ℕ, P (((1/2 : ℝ)^n) • v) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  exact (ae_all_iff.mpr fun n : ℕ ↦
    (Measure.quasiMeasurePreserving_smul volume (pow_ne_zero n (by norm_num : (1/2 : ℝ) ≠ 0))).tendsto_ae.eventually h).exists

private theorem eventually_blackboard_pieces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Space → Space} (smooth : ContDiff ℝ ∞ (uncurry f)) (zero : f 0 = id)
    (P : SmoothPatch) : ∀ᶠ a in 𝓝 0, P.IsBlackboard → ∀ u ∈ unitSquare,
      0 < projectedJacobian (f a ∘ P.param) u := by
  by_cases h : P.IsBlackboard
  · have sm : ContDiff ℝ ∞ (uncurry (fun a ↦ f a ∘ P.param)) :=
      smooth.comp (contDiff_fst.prodMk (P.smooth.comp contDiff_snd))
    exact (h.eventually_pos sm (by rw [zero]; rfl)).mono fun _ ha _ ↦ ha
  · exact Eventually.of_forall fun _ hb ↦ (h hb).elim

/-- Realize a generic smooth perturbation supported inside the open slab and
outside the coupon columns. The same member of the family preserves all
initially positive band and annulus charts on their full squares. -/
theorem ColoredRibbonSurface.exists_relative_perturbation (G : ColoredRibbonSurface C s t)
    (F : Fin G.surface.coupons → CouponFrame) (flat : ∀ i, (F i).Realizes (G.surface.coupon i))
    (black : ∀ i, (G.surface.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.surface.location p ∈ (F i).rectangle ↔ G.surface.AttachedAt p i)
    (f : (ℝ × ℝ) → Space → Space) (sm : ContDiff ℝ ∞ (uncurry f)) (zero : f 0 = id)
    {K : Set Space} (hk : IsCompact K)
    (inside : ∀ x ∈ K, x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, picture x ∉ (F i).rectangle)
    (off : ∀ a x, x ∉ K → f a x = x) {P : (ℝ × ℝ) → Prop} (generic : ∀ᵐ a, P a) :
    ∃ (a : ℝ × ℝ) (I : AmbientIsotopy) (hI : I.FixesCollars), let H := G.moved I hI
      P a ∧ I.endpoint = f a ∧
      (∀ i, (F i).Realizes (H.surface.coupon i) ∧ (H.surface.coupon i).IsBlackboard) ∧
      (∀ p i, H.surface.location p ∈ (F i).rectangle ↔ H.surface.AttachedAt p i) ∧
      (∀ b, (G.surface.band b).IsBlackboard → (H.surface.band b).IsBlackboard) ∧
      (∀ j, (G.surface.annulus j).IsBlackboard → (H.surface.annulus j).IsBlackboard) := by
  obtain ⟨v,hv⟩ := exists_ray generic
  let line (r : ℝ) := r • v
  have sl : ContDiff ℝ ∞ line := contDiff_id.smul contDiff_const
  have ev := AmbientIsotopy.eventually_exists_of_compact_family (F := fun r ↦ f (line r))
    (sm.comp ((sl.comp contDiff_fst).prodMk contDiff_snd)) hk (fun x hx ↦ (inside x hx).1)
    (fun r ↦ off (line r)) (by simp [line,zero])
  have lim : Tendsto (fun n : ℕ ↦ (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have raylim := (sl.continuous.tendsto 0).comp lim
  change Tendsto (fun n : ℕ ↦ line ((1/2 : ℝ)^n)) atTop (𝓝 (line 0)) at raylim
  rw [show line 0 = 0 by simp [line]] at raylim
  obtain ⟨n,⟨⟨I,eq,fix⟩,bands⟩,rings⟩ := (((lim.eventually ev).and (raylim.eventually
    (eventually_all.mpr fun b ↦ eventually_blackboard_pieces sm zero (G.surface.band b).toSmoothPatch))).and
    (raylim.eventually (eventually_all.mpr fun j ↦ eventually_blackboard_pieces sm zero
      (G.surface.annulus j).toSmoothPatch))).exists
  let a := line ((1/2 : ℝ)^n)
  have stat (x) (hx : x ∉ K) : I.endpoint x = x := fix 1 x hx
  have hI := AmbientIsotopy.fixesCollars_of_eqOn_compl hk (fun x hx ↦ (inside x hx).1) (fun x _ ↦ stat x)
  refine ⟨a,I,hI,hv n,eq,?_,?_,?_,?_⟩
  · intro i
    apply G.surface.coupon_moved_of_fixed_germ I hI i (flat i) (black i)
    intro x hx
    have hR := ((flat i).1 ▸ hx).1
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds (fun h ↦ (inside x h).2 i hR)] with y hy
    exact stat y hy
  · intro p i
    let e := G.surface.movedCorePoints I hI
    obtain ⟨v,rfl⟩ := e.surjective p
    let x := G.surface.coreCurve v.1 v.2.val
    have loc : (G.moved I hI).surface.location (e v) = picture (I.endpoint x) := by
      obtain ⟨b | j,u⟩ := v <;> rfl
    have att : (G.moved I hI).surface.AttachedAt (e v) i ↔ G.surface.AttachedAt v i := by
      obtain ⟨b | j,u⟩ := v <;> rfl
    rw [loc,att,← contacts]
    have stay (y : Space) (hy : picture y ∈ (F i).rectangle) : I.endpoint y = y :=
      stat _ (fun h ↦ (inside _ h).2 i hy)
    have hx := G.surface.in_slab x (G.surface.core_mem_support v)
    constructor
    · intro hy
      have h := I.leftInvOn_endpoint.injOn (I.maps_slab 1 ⟨zero_le_one,le_rfl⟩ hx) hx
        (stay _ hy)
      change picture x ∈ _
      exact (congrArg (fun y ↦ picture y ∈ (F i).rectangle) h).mp hy
    · intro hy
      rwa [stay x hy]
  · intro b hb
    change ∀ u ∈ unitSquare, 0 < projectedJacobian (I.endpoint ∘ (G.surface.band b).param) u
    rw [eq]
    exact bands b hb
  · intro j hj
    change ∀ u ∈ unitSquare, 0 < projectedJacobian (I.endpoint ∘ (G.surface.annulus j).param) u
    rw [eq]
    exact rings j hj

end Turaev94.RibbonGraphs
