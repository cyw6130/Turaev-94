/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.CriticalLocus
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse
import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# A picture cutoff for coincident and critical core points

The closure of the off-diagonal coincidence locus can reach a diagonal
parameter only where local injectivity fails. At a protected coupon or
boundary point there is a unique spatial lift, it is a band end, and height
is a local coordinate on that band. This keeps the entire closed coincidence
locus away from the protected columns.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l) {F : Fin G.coupons → CouponFrame}

private theorem depth_at_attachment {q : Fin G.coupons} (flat : (F q).Realizes (G.coupon q))
    {p : G.CorePoint} (a : G.AttachedAt p q) : G.depthCoord p = (F q).depth := by
  obtain ⟨b | j,u⟩ := p
  · obtain ⟨e,s,i,hu,h⟩ := a
    have base : G.coreCurve (.inl b) u.val ∈ (G.band b).base e :=
      ⟨1/2,by norm_num,by change _ = (G.band b).param (1/2,u.val); rw [hu]⟩
    exact (flat.1 ▸ ((G.band_coupon b q _).mpr ⟨e,s,i,h,base⟩).2).2
  · exact a.elim

private theorem depth_at_boundary (p : G.CorePoint) (h : (G.location p).2 ∉ Ioo (0 : ℝ) 1) :
    G.depthCoord p = 0 := by
  let x := G.coreCurve p.1 p.2.val
  have mem : (x.1,x.2.1,x.2.2) ∈ G.support := G.core_mem_support p
  have hz := G.in_slab x mem
  change x.2.2 ∉ Ioo (0 : ℝ) 1 at h
  rcases hz.1.eq_or_lt with eq | lo
  · rw [← eq] at mem
    obtain ⟨_,slot⟩ := (G.mem_bottom_iff _ _).mp mem
    exact slot.2.1
  · have eq := hz.2.eq_of_not_lt (fun hi ↦ h ⟨lo,hi⟩)
    rw [eq] at mem
    obtain ⟨_,slot⟩ := (G.mem_top_iff _ _).mp mem
    exact slot.2.1

/-- A smooth cutoff equals one near every projected coincidence of distinct
points and every horizontal tangent. Its closed support misses all coupon
rectangles and both boundary lines. -/
theorem exists_crossing_cutoff (flat : ∀ i, (F i).Realizes (G.coupon i))
    (black : ∀ i, (G.coupon i).IsBlackboard)
    (contacts : ∀ p i, G.location p ∈ (F i).rectangle ↔ G.AttachedAt p i) :
    ∃ b : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ u ∈ tsupport b, u.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, u ∉ (F i).rectangle) ∧
      (∀ p : G.CorePoint, (G.tangent p).2 = 0 → b =ᶠ[𝓝 (G.location p)] fun _ ↦ 1) ∧
      ∀ p q : G.CorePoint, p ≠ q → G.location p = G.location q → b (G.location p) = 1 := by
  classical
  let U := {u : ℝ × ℝ | u.2 ∈ Ioo (0 : ℝ) 1} ∩ ⋂ i, (F i).rectangleᶜ
  have op : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_iInter_of_finite fun _ ↦ (isClosed_Icc.prod isClosed_Icc).isOpen_compl)
  let bad (r s : G.Strand) := {w : ℝ × ℝ | w ∈ unitSquare ∧
    G.projectedCore r w.1 = G.projectedCore s w.2 ∧ G.coreCurve r w.1 ≠ G.coreCurve s w.2}
  let first (r : G.Strand) (w : ℝ × ℝ) := G.projectedCore r w.1
  let S (r s : G.Strand) := first r '' closure (bad r s)
  have param {r s w} (h : w ∈ closure (bad r s)) : w ∈ unitSquare :=
    (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr (fun w (hx : w ∈ bad r s) ↦ hx.1) h
  have compact (r s) : IsCompact (S r s) := ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    isClosed_closure (fun _ h ↦ param h)).image ((G.contDiff_projectedCore r).continuous.comp continuous_fst)
  have sub (r s) : S r s ⊆ U := by
    rintro _ ⟨⟨u,v⟩,hw,rfl⟩
    by_contra outside
    obtain ⟨hu,hv⟩ := param hw
    let p := G.corePointAt r u (G.admissibleParameter_of_mem_Icc r hu)
    let q := G.corePointAt s v (G.admissibleParameter_of_mem_Icc s hv)
    have locp : G.location p = G.projectedCore r u := G.location_corePointAt ..
    have locq : G.location q = G.projectedCore s v := G.location_corePointAt ..
    have eq : G.projectedCore r u = G.projectedCore s v :=
      (isClosed_eq ((G.contDiff_projectedCore r).continuous.comp continuous_fst)
        ((G.contDiff_projectedCore s).continuous.comp continuous_snd)).closure_subset_iff.mpr
        (fun w (hx : w ∈ bad r s) ↦ hx.2.1) hw
    have same := locp.trans (eq.trans locq.symm)
    have blocked : (G.location p).2 ∉ Ioo (0 : ℝ) 1 ∨ ∃ i, G.location p ∈ (F i).rectangle := by
      by_contra! hn
      apply outside
      change G.projectedCore r u ∈ U
      rw [← locp]
      exact ⟨hn.1,mem_iInter.mpr hn.2⟩
    have depth : G.depthCoord p = G.depthCoord q := by
      rcases blocked with hz | ⟨i,hit⟩
      · exact (G.depth_at_boundary p hz).trans (G.depth_at_boundary q (same ▸ hz)).symm
      · exact (G.depth_at_attachment (flat i) ((contacts p i).mp hit)).trans
          (G.depth_at_attachment (flat i) ((contacts q i).mp (same ▸ hit))).symm
    have he : p = q := by_contra fun ne ↦ G.depthCoord_ne_of_location_eq ne same depth
    have hrs : r = s := congrArg Sigma.fst he
    subst s
    cases r with
    | inr j =>
      rcases blocked with no | ⟨i,hit⟩
      · exact no (G.core_height_interior (p := p) trivial)
      · exact (contacts p i).mp hit
    | inl j =>
      have huv : u = v := congrArg (fun x : G.CorePoint ↦ x.2.val) he
      subst v
      have dz : deriv (G.heightFunction (.inl j)) u ≠ 0 := by
        intro h
        have crit : (G.tangent p).2 = 0 := (G.deriv_heightFunction p).symm.trans h
        have hi := G.critical_interior_avoids_frames flat black contacts p crit
        exact blocked.elim (fun n ↦ n hi.2.1) (fun ⟨i,hit⟩ ↦ hi.2.2 i hit)
      let f := G.heightFunction (.inl j)
      have df := ((G.contDiff_projectedCore (.inl j)).snd.hasStrictDerivAt
        (x := u) (by decide)).hasStrictFDerivAt_equiv dz
      let e := df.toOpenPartialHomeomorph f
      have nh : e.source ∈ 𝓝 u := e.open_source.mem_nhds df.mem_toOpenPartialHomeomorph_source
      have avoids : (bad (.inl j) (.inl j))ᶜ ∈ 𝓝 (u,u) := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds nh,
          continuous_snd.continuousAt.preimage_mem_nhds nh] with w h₁ h₂ hbad
        exact hbad.2.2 (congrArg _ (e.injOn h₁ h₂ (congrArg Prod.snd hbad.2.1)))
      exact (mem_closure_iff_nhds.mp hw _ avoids).elim (fun _ h ↦ h.1 h.2)
  let A := (fun p : G.CorePoint ↦ G.coreCurve p.1 p.2.val) '' {p | (G.tangent p).2 = 0}
  have hA : IsCompact (picture '' A) := G.isCompact_critical_core.image (continuous_fst.prodMk continuous_snd.snd)
  obtain ⟨b,hb,hc,hs,one⟩ := exists_smooth_plateau
    (hA.union (isCompact_iUnion fun r ↦ isCompact_iUnion (compact r))) op (union_subset (by
      rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have h := G.critical_interior_avoids_frames flat black contacts p hp
      exact ⟨h.2.1,mem_iInter.mpr h.2.2⟩) (iUnion_subset fun r ↦ iUnion_subset (sub r)))
  refine ⟨b,hb,hc,fun u hu ↦ ⟨(hs hu).1,mem_iInter.mp (hs hu).2⟩,?_,?_⟩
  · intro p hp
    exact one _ (Or.inl ⟨_,⟨p,hp,rfl⟩,rfl⟩)
  · intro p q ne eq
    apply (one (G.location p) (Or.inr ?_)).self_of_nhds
    exact mem_iUnion.mpr ⟨p.1,mem_iUnion.mpr ⟨q.1,(p.2.val,q.2.val),subset_closure
      ⟨⟨G.coreParam_mem_Icc p,G.coreParam_mem_Icc q⟩,eq,fun h ↦ ne (G.injective_corePoint h)⟩,rfl⟩⟩

end Turaev94.RibbonGraphs.RibbonSurface
