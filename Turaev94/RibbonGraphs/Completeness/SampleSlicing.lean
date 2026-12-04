/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
public import Turaev94.RibbonGraphs.Completeness.CouponMovie
import Turaev94.RibbonGraphs.Completeness.CouponLocalization
import Turaev94.RibbonGraphs.CategoryLaws.LocalizedIsotopy
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsMap
import Turaev94.RibbonGraphs.ProjectionProofs.MorseToSliced
import Turaev94.RibbonGraphs.StandardPosition.Assembly

/-!
# Sliced representatives at sample times of an ambient isotopy

A compact part of the open slab stays uniformly away from the boundary
planes throughout the movie. Localizing each sampled motion there keeps its
ambient germs on the marked pieces and gives collared material surfaces.
Each of these surfaces admits a blackboard representative with a complete
slicing and the same coupon count.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set Filter StandardProjection
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Put a colored surface into Morse standard position and slice it. The slicing
represents the original isotopy class, including its coupon count. -/
theorem ColoredRibbonSurface.exists_slicedProjection (G : ColoredRibbonSurface C s t) :
    ∃ (H : ColoredRibbonSurface C s t) (D : StandardProjection H) (d : D.SlicedProjection),
      d.realization = G.isotopyClass ∧ H.surface.coupons = G.surface.coupons := by
  obtain ⟨P,E,eqP,_,morse,_⟩ := G.exists_morse_standardProjection
  obtain ⟨H,D,d,eqH,_⟩ := E.exists_slicedProjection_of_morseStandardProjection morse
  have eq := eqH.trans eqP
  obtain ⟨_,⟨m⟩⟩ := (H.isotopyClass_eq_iff G).mp eq
  exact ⟨H,D,d,eq,Fin.equiv_iff_eq.mp ⟨m.coupons⟩⟩

/-- Realize any prescribed samples by motions fixing a common collar. On the
marked compact set each endpoint has the ambient germ of the original movie
at that sample, including its spatial differential. -/
theorem AmbientIsotopy.exists_collared_samples (I : AmbientIsotopy)
    {K : Set Space} (compact : IsCompact K) (inside : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1)
    {ι : Type*} (τ : ι → unitInterval) :
    ∃ δ > (0 : ℝ), ∃ J : ι → AmbientIsotopy,
      (∀ i p, p.2.2 ≤ δ ∨ 1-δ ≤ p.2.2 → (J i).endpoint p = p) ∧
      ∀ i, ∀ p ∈ K, (J i).endpoint =ᶠ[𝓝 p] fun x ↦ I.forward ((τ i).val,x) := by
  let z (p : Space) := p.2.2
  have sz : Continuous z := continuous_snd.snd
  obtain ⟨δ,pos,away⟩ := exists_collar_width ((I.isCompact_track compact).image sz)
    (by rintro _ ⟨_,⟨⟨t,p⟩,⟨ht,hp⟩,rfl⟩,rfl⟩; exact I.height_mem_Ioo ht (inside p hp))
  let B := z ⁻¹' (Iic δ ∪ Ici (1-δ))
  have closed : IsClosed B := (isClosed_Iic.union isClosed_Ici).preimage sz
  let one (i : ι) := I.atTime (τ i).val (τ i).property
  have disj (i : ι) : Disjoint ((one i).track K) B := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨t,p⟩,⟨ht,hp⟩,rfl⟩ h
    have mem : (τ i).val*t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (τ i).property.1 ht.1,
        (mul_le_mul_of_nonneg_right (τ i).property.2 ht.1).trans (by simpa using ht.2)⟩
    have bounds := away _ ⟨_,⟨((τ i).val*t,p),⟨mem,hp⟩,rfl⟩,rfl⟩
    exact h.elim bounds.1.not_ge bounds.2.not_ge
  choose J germ _ fixed using fun i ↦ (one i).exists_localized_motion compact closed (disj i)
  refine ⟨δ,pos,J,fun i p h ↦ fixed i 1 p h,?_⟩
  intro i p hp
  have nb : slab ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.preimage sz).mem_nhds (inside p hp))
    (fun _ hx ↦ Ioo_subset_Icc_self hx)
  have near := germ i p hp
  rw [nhdsWithin_eq_nhds.mpr nb] at near
  simpa only [one, AmbientIsotopy.atTime_endpoint] using near

/-- Choose a collared material surface and a sliced representative at each time.
The material charts agree with the prescribed motion near every coupon and
on any additional compact part of the open slab specified by the caller. -/
theorem AmbientIsotopy.exists_sliced_samples (I : AmbientIsotopy) (G : ColoredRibbonSurface C s t)
    {K : Set Space} (compact : IsCompact K) (inside : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1)
    {ι : Type*} (τ : ι → unitInterval) :
    ∃ (J : ι → AmbientIsotopy) (hc : ∀ i, (J i).Collared)
      (H : ι → ColoredRibbonSurface C s t) (D : ∀ i, StandardProjection (H i))
      (d : ∀ i, (D i).SlicedProjection),
      (∀ i p, p ∈ K ∨ (∃ q, p ∈ (G.surface.coupon q).support) →
        (J i).endpoint =ᶠ[𝓝 p] fun x ↦ I.forward ((τ i).val,x)) ∧
      ∀ i, (d i).realization = ((J i).mapColoredSurface G (hc i)).isotopyClass ∧
        (H i).surface.coupons = G.surface.coupons := by
  let coupons := ⋃ q, (G.surface.coupon q).support
  have cp : IsCompact coupons := isCompact_iUnion fun q ↦ (G.surface.coupon q).isCompact_support
  obtain ⟨δ,pos,J,fixed,germ⟩ := I.exists_collared_samples (compact.union cp)
    (fun p h ↦ h.elim (inside p) (fun h ↦ by
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      exact G.surface.coupon_interior q hq)) τ
  have hc (i) : (J i).Collared := ⟨δ,pos,fun p h ↦ fixed i p (h.imp LT.lt.le LT.lt.le)⟩
  choose H D d eq count using fun i ↦ ((J i).mapColoredSurface G (hc i)).exists_slicedProjection
  exact ⟨J,hc,H,D,d,fun i p h ↦ germ i p (h.imp_right mem_iUnion.mpr),fun i ↦ ⟨eq i,count i⟩⟩

namespace StandardProjection

/-- Sample an endpoint-matched movie at regular coupon-center times. The first
and last words are the given sliced words. Each interior slicing represents
its collared material surface. The marked germs, center gaps, and adjacent
orders all refer to one ambient movie. After choosing that movie one may
insert any finite set of interior exceptional times in the partition. -/
theorem exists_sliced_coupon_samples_of_realization_eq {G H : ColoredRibbonSurface C s t}
    {D : StandardProjection G} {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection)
    (eq : d.realization = e.realization) {K : Set Space} (compact : IsCompact K)
    (inside : ∀ p ∈ K, p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ (I : AmbientIsotopy) (B : Finset ℝ), Nonempty (ColoredMatching I G H) ∧
      (∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) 1 ∧ ¬ Function.Injective (fun i ↦
        (I.forward (t,CouponFrame.ambientPoint (D.frame i).center)).2.2)) ∧
      ∀ extra : Finset ℝ, (∀ t ∈ extra, t ∈ Ioo (0 : ℝ) 1) →
      ∃ (N : ℕ) (τ : Fin (N+1) → unitInterval)
      (J : Fin (N+1) → AmbientIsotopy) (hc : ∀ j, (J j).Collared)
      (S : Fin (N+1) → ColoredRibbonSurface C s t) (P : ∀ j, StandardProjection (S j))
      (w : ∀ j, (P j).SlicedProjection),
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧
      (∀ j, (τ j).val ∉ B ∪ extra) ∧
      (∀ j : Fin N, (Ioo (τ j.castSucc).val (τ j.succ).val ∩ ((B ∪ extra : Finset ℝ) : Set ℝ)).ncard =
        if (B ∪ extra).Nonempty then 1 else 0) ∧
      (w 0).readWord = d.readWord ∧ (w (Fin.last N)).readWord = e.readWord ∧
      (∀ j, (w j).realization = ((J j).mapColoredSurface G (hc j)).isotopyClass) ∧
      (∀ j p, p ∈ K ∨ (∃ q, p ∈ (G.surface.coupon q).support) →
        (J j).endpoint =ᶠ[𝓝 p] fun x ↦ I.forward ((τ j).val,x)) ∧
      let z (i : Fin G.surface.coupons) (j : Fin (N+1)) :=
        (I.forward ((τ j).val,CouponFrame.ambientPoint (D.frame i).center)).2.2
      (∃ δ > (0 : ℝ), ∀ j i k, i ≠ k → δ ≤ |z i j - z k j|) ∧
      ∀ j : Fin N, (∀ i k, z i j.castSucc < z k j.castSucc ↔ z i j.succ < z k j.succ) ∨
        ∃ p : Fin G.surface.coupons × Fin G.surface.coupons, p.1 < p.2 ∧
          (z p.1 j.castSucc < z p.2 j.castSucc ↔ z p.2 j.succ < z p.1 j.succ) ∧
          ∀ i k, i < k → (i,k) ≠ p → (z i j.castSucc < z k j.castSucc ↔ z i j.succ < z k j.succ) := by
  obtain ⟨I,m,B,bad,simple⟩ := exists_simple_coupon_movie_of_realization_eq d e eq
  refine ⟨I,B,m,bad,?_⟩
  intro extra interior
  let z (i : Fin G.surface.coupons) (x : ℝ) := (I.forward (x,CouponFrame.ambientPoint (D.frame i).center)).2.2
  have smooth (i) : Differentiable ℝ (z i) :=
    ((I.smooth.comp (contDiff_id.prodMk (contDiff_const (c := CouponFrame.ambientPoint (D.frame i).center)))).snd.snd).differentiable (by decide)
  obtain ⟨N,v,mono,first,last,miss,gaps,orders,gap⟩ := exists_joint_regular_times z smooth B extra interior bad simple
  let τ (j : Fin (N+1)) : unitInterval := ⟨v j,first ▸ mono.monotone (Fin.zero_le j),last ▸ mono.monotone (Fin.le_last j)⟩
  obtain ⟨J,hc,S,P,w,germ,classes⟩ := I.exists_sliced_samples G compact inside τ
  have ne : (Fin.last N : Fin (N+1)) ≠ 0 := fun he ↦ zero_ne_one (first.symm.trans ((congrArg v he.symm).trans last))
  let sample (j : Fin (N+1)) : (A : ColoredRibbonSurface C s t) × (Q : StandardProjection A) × Q.SlicedProjection :=
    if j = 0 then ⟨G,D,d⟩ else if j = Fin.last N then ⟨H,E,e⟩ else ⟨S j,P j,w j⟩
  have lo : sample 0 = ⟨G,D,d⟩ := ite_eq_left rfl
  have hi : sample (Fin.last N) = ⟨H,E,e⟩ := (ite_eq_right ne).trans (ite_eq_left rfl)
  refine ⟨N,τ,J,hc,fun j ↦ (sample j).1,fun j ↦ (sample j).2.1,fun j ↦ (sample j).2.2,
    fun _ _ h ↦ mono h,Subtype.ext first,Subtype.ext last,miss,gaps,?_,?_,?_,germ,gap,orders⟩
  · change (sample 0).2.2.readWord = _
    rw [lo]
  · change (sample (Fin.last N)).2.2.readWord = _
    rw [hi]
  · intro j
    change (sample j).2.2.realization = _
    have h := ((J j).ambientIsotopic_mapColoredSurface G (hc j)).isotopyClass_eq
    by_cases h0 : j = 0
    · subst j
      rw [lo]
      exact h
    by_cases h1 : j = Fin.last N
    · subst j
      rw [hi]
      exact eq.symm.trans h
    · have mid : sample j = ⟨S j,P j,w j⟩ := (ite_eq_right h0).trans (ite_eq_right h1)
      rw [mid]
      exact (classes j).1

end StandardProjection

end Turaev94.RibbonGraphs
