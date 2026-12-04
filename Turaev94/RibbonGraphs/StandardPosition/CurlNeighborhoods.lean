/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.VerticalSites
public import Turaev94.RibbonGraphs.StandardPosition.AxialCurl
import Turaev94.RibbonGraphs.StandardPosition.CurlProfile
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Curl insertion on isolated vertical arcs

Compactness isolates each chosen parameter window from every other sheet.
The curl isotopies can therefore be composed with exact germ control over
all centerlines, including the seam lifts on annular components.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function StandardPosition
open scoped ContDiff Topology

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem spatial_site_neighborhood {i : G.Strand} {u : ℝ} {B : Set ℝ} (nb : B ∈ 𝓝 u)
    (uniq : ∀ j t, t ∈ Icc (0 : ℝ) 1 → G.coreCurve j t = G.coreCurve i u → j = i ∧ t = u) :
    ∀ᶠ x in 𝓝 (G.coreCurve i u), ∀ j t, t ∈ Icc (0 : ℝ) 1 →
      G.coreCurve j t = x → j = i ∧ t ∈ B := by
  apply eventually_all.mpr
  intro j
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  by_cases eq : G.coreCurve j t = G.coreCurve i u
  · obtain ⟨ij,rfl⟩ := uniq j _ ht eq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds nb] with p hp _
    exact ⟨ij,hp⟩
  · filter_upwards [(isOpen_ne_fun ((G.contDiff_coreCurve j).continuous.comp continuous_snd) continuous_fst).mem_nhds eq]
      with p hp he
    exact (hp he).elim

/-- Realize the prescribed integral curls simultaneously. On each turn window
the endpoint differential sends every material plane of the prescribed
phase to positive picture orientation. Outside that window its germ on the
strand is the identity. -/
theorem exists_curl_motion (F : Fin G.coupons → CouponFrame) (n : G.Strand → ℤ)
    (u : G.Strand → ℝ) (sites : ∀ i, let c := G.coreCurve i (u i)
      u i ∈ Ioo (0 : ℝ) 1 ∧ c.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      (∀ q, picture c ∉ (F q).rectangle) ∧ deriv (G.heightFunction i) (u i) ≠ 0 ∧
      (∀ᶠ t in 𝓝 (u i), G.coreCurve i t = (c.1,c.2.1,G.heightFunction i t)) ∧
      ∀ j t, t ∈ Icc (0 : ℝ) 1 → G.coreCurve j t = c → j = i ∧ t = u i) :
    ∃ (v : G.Strand → ℝ → ℝ) (S : G.Strand → Set ℝ) (J : AmbientIsotopy) (A : Set Space),
      (∀ i, ContDiff ℝ ∞ (v i)) ∧ (∀ i, v i =ᶠ[𝓝 0] fun _ ↦ 0) ∧ (∀ i, v i =ᶠ[𝓝 1] fun _ ↦ 1) ∧
      (∀ i, IsCompact (S i)) ∧ (∀ i, S i ⊆ Ioo 0 1) ∧ IsCompact A ∧
      (∀ x ∈ A, x.2.2 ∈ Ioo (0 : ℝ) 1 ∧ ∀ q, picture x ∉ (F q).rectangle) ∧
      (∀ x ∉ A, J.endpoint x = x) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → t ∉ S i → (v i t = 0 ∨ v i t = 1) ∧
        J.endpoint =ᶠ[𝓝 (G.coreCurve i t)] id) ∧
      ∀ i t, t ∈ S i → ∀ (W : Space) (a r : ℝ), 0 < r →
        let T := deriv (G.coreCurve i) t
        let h := (Real.sqrt (pictureSpeedSq T))⁻¹
        let θ := (n i : ℝ)*(2*Real.pi)*v i t
        let L := fderiv ℝ J.endpoint (G.coreCurve i t)
        W = a • T + r • ((Real.cos θ) • (h*T.2.2,0,-(h*T.1)) + (Real.sin θ) • (0,1,0)) →
          0 < pictureArea (picture (L W)) (picture (L T)) := by
  classical
  let c i := G.coreCurve i (u i)
  let z := G.heightFunction
  let f (i : G.Strand) (t : ℝ) : Space := ((c i).1,(c i).2.1,z i t)
  let B i := {t | G.coreCurve i =ᶠ[𝓝 t] f i}
  have sz (i) : ContDiff ℝ ∞ (z i) := (G.contDiff_coreCurve i).snd.snd
  have nb i : B i ∈ 𝓝 (u i) := (sites i).2.2.2.2.1.eventually_nhds
  choose a b interior within ins profile using fun i ↦ exists_turn_window (sz i) (sites i).1 (sites i).2.2.2.1 (nb i)
  let S i := Icc (a i) (b i)
  have atsite i : S i ∈ 𝓝 (u i) := Icc_mem_nhds (interior i).1 (interior i).2
  choose O cap opO inO using fun i ↦ mem_nhds_iff.mp (G.spatial_site_neighborhood (atsite i) (sites i).2.2.2.2.2)
  let V := {x : Space | x.2.2 ∈ Ioo (0 : ℝ) 1} ∩ ⋂ q, {x : Space | picture x ∉ (F q).rectangle}
  have opV : IsOpen V := (isOpen_Ioo.preimage continuous_snd.snd).inter (isOpen_iInter_of_finite fun _ ↦
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl.preimage (continuous_fst.prodMk continuous_snd.snd))
  have inj : Injective c := fun {i j} eq ↦ ((sites j).2.2.2.2.2 i (u i) ⟨(sites i).1.1.le,(sites i).1.2.le⟩ eq).1
  obtain ⟨P,hood,dis⟩ := exists_disjoint_site_opens c inj opV (fun i ↦ ⟨(sites i).2.1,mem_iInter.mpr (sites i).2.2.1⟩)
  let U i := P i ∩ O i
  have safe i : U i ⊆ V := fun _ hx ↦ (hood i).2.2 hx.1
  have openU i : IsOpen (U i) := (hood i).1.inter (opO i)
  have select i := ((profile i).and (exists_positive_axial_curl (n i) (openU i) (fun _ hx ↦ (safe i hx).1)
    (show c i ∈ U i from ⟨(hood i).2.1,inO i⟩))).exists
  choose h prof models using select
  choose v sv lo hi plate phase using prof
  choose I K cp sub fix axis using models
  obtain ⟨J,agree,off⟩ := AmbientIsotopy.exists_disjoint_composite I K U sub openU
    (fun i _ hx ↦ ⟨(safe i hx).1.1.le,(safe i hx).1.2.le⟩)
    (fun i j ne ↦ (dis ne).mono inter_subset_left inter_subset_left) fix
  let A := ⋃ i, K i
  have cpA : IsCompact A := isCompact_iUnion cp
  have inside {x} (hx : x ∈ A) : x ∈ V := by obtain ⟨i,hi⟩ := mem_iUnion.mp hx; exact safe i (sub i hi)
  have isolate {j i t} (ht : t ∈ Icc (0 : ℝ) 1) (hx : G.coreCurve j t ∈ U i) : j = i ∧ t ∈ S i :=
    cap i hx.2 j t ht rfl
  have idJ {x} (hx : x ∉ A) : J.endpoint =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (cpA.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ off y hy
  refine ⟨v,S,J,A,sv,lo,hi,fun _ ↦ isCompact_Icc,ins,cpA,fun _ hx ↦ ⟨(inside hx).1,mem_iInter.mp (inside hx).2⟩,off,?_,?_⟩
  · intro i t ht out
    refine ⟨plate i t out,idJ (fun hx ↦ ?_)⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨rfl,mem⟩ := isolate ht (sub j hj)
    exact out mem
  · intro i t ht W a' r pos T h' θ L width
    have mem : t ∈ Icc (0 : ℝ) 1 := ⟨(ins i ht).1.le,(ins i ht).2.le⟩
    have germ : J.endpoint =ᶠ[𝓝 (G.coreCurve i t)] (I i).endpoint := by
      by_cases hx : G.coreCurve i t ∈ A
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨rfl,_⟩ := isolate mem (sub j hj)
        exact agree _ _ (sub _ hj)
      · have away : G.coreCurve i t ∉ K i := fun hh ↦ hx (mem_iUnion.mpr ⟨i,hh⟩)
        exact (idJ hx).trans (Filter.mem_of_superset ((cp i).isClosed.isOpen_compl.mem_nhds away)
          fun y hy ↦ (fix i y hy).symm)
    have eq : G.coreCurve i =ᶠ[𝓝 t] f i := within i ht
    let d := deriv (z i) t
    have df : deriv (f i) t = (0,0,d) := ((hasDerivAt_const t (c i).1).prodMk
      ((hasDerivAt_const t (c i).2.1).prodMk ((sz i).differentiable (by decide) t).hasDerivAt)).deriv
    apply oriented_axial_curl_pos L (n i) ((z i t-(c i).2.2)/h i) (v i t) d (phase i t ht) _ (eq.deriv_eq.trans df) a' r pos width
    dsimp only [L]
    rw [germ.fderiv_eq,eq.self_of_nhds]
    exact axis i (z i t)

end Turaev94.RibbonGraphs.RibbonSurface
