/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile
public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsRepresentative
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Ambient realization of marked height displacements

A cutoff in depth makes a picture-plane perturbation compactly supported in the
slab. The cutoff is one on the entire ribbon surface and on the plane of depth
zero. Consequently both branches of a double point undergo the same picture
motion, and injectivity on the depth-zero plane excludes new coincidences.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set Filter Function
open scoped Topology ContDiff

/-- Vertical displacement by a function of the two picture coordinates. -/
def pictureHeightShift (f : (ℝ × ℝ) → ℝ) (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1,p.2 + a * f p)

private theorem fixesCollars_of_compact_support {I : AmbientIsotopy} {K : Set Space}
    (compact : IsCompact K) (inside : ∀ x ∈ K, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (fix : ∀ x ∉ K, I.endpoint x = x) : I.FixesCollars := by
  have small : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ K, δ < x.2.2 ∧ x.2.2 < 1-δ := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    have hi := inside x hx
    exact ((isOpen_lt continuous_fst continuous_snd.snd.snd).inter
      (isOpen_lt continuous_snd.snd.snd (continuous_const.sub continuous_fst))).mem_nhds
        (show (0 : ℝ) < x.2.2 ∧ x.2.2 < 1-0 by simpa using hi)
  obtain ⟨δ,h,hd⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨δ,hd,fun x _ hcol ↦ fix x (fun hx ↦ hcol.elim (h x hx).1.not_ge (h x hx).2.not_ge)⟩

/-- Realize a small vertical picture displacement on an entire compact set by a
collar-fixing ambient isotopy. Its restriction to picture coordinates on the slab is injective. -/
theorem eventually_exists_pictureHeightShift_isotopy {K : Set Space} (compact : IsCompact K)
    {f : (ℝ × ℝ) → ℝ} (smooth : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (inside : ∀ x ∈ tsupport f, x.2 ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∃ I : AmbientIsotopy, I.FixesCollars ∧
      (∀ t p, picture p ∉ tsupport f → I.forward (t,p) = p) ∧
      (∀ p ∈ K, ∀ᶠ u in 𝓝 p, picture (I.endpoint u) = pictureHeightShift f a (picture u) ∧
        (I.endpoint u).2.1 = u.2.1) ∧
      InjOn (pictureHeightShift f a) (univ ×ˢ Icc (0 : ℝ) 1) := by
  let depth (p : Space) := p.2.1
  let depths := insert 0 (depth '' K)
  have hD : IsCompact depths := (compact.image continuous_snd.fst).insert 0
  obtain ⟨χ,hχ,kχ,_,one⟩ := exists_smooth_plateau hD isOpen_univ (subset_univ _)
  let merge (p : (ℝ × ℝ) × ℝ) : Space := (p.1.1,p.2,p.1.2)
  let S := merge '' (tsupport f ×ˢ tsupport χ)
  have hS : IsCompact S := (hc.prod kχ).image (continuous_fst.fst.prodMk
    (continuous_snd.prodMk continuous_fst.snd))
  have memS (p : Space) : p ∈ S ↔ picture p ∈ tsupport f ∧ depth p ∈ tsupport χ := by
    constructor
    · rintro ⟨⟨x,y⟩,hm,rfl⟩
      exact hm
    · exact fun h ↦ ⟨(picture p,depth p),h,rfl⟩
  let F (a : ℝ) (p : Space) : Space := (p.1,p.2.1,p.2.2 + a * f (picture p) * χ (depth p))
  have sm : ContDiff ℝ ∞ (uncurry F) :=
    contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.add
      ((contDiff_fst.mul (smooth.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd))).mul
        (hχ.comp contDiff_snd.snd.fst))))
  have id_off (a : ℝ) (p : Space) (hp : p ∉ S) : F a p = p := by
    by_cases h : picture p ∈ tsupport f
    · have hd : depth p ∉ tsupport χ := fun hy ↦ hp ((memS p).mpr ⟨h,hy⟩)
      simp [F,image_eq_zero_of_notMem_tsupport hd]
    · simp [F,image_eq_zero_of_notMem_tsupport h]
  have hInt : ∀ p ∈ S, p.2.2 ∈ Ioo (0 : ℝ) 1 := fun p hp ↦ inside (picture p) ((memS p).mp hp).1
  filter_upwards [AmbientIsotopy.eventually_exists_of_compact_family sm hS hInt id_off
    (show F 0 = id by funext p; simp [F])] with a ⟨I,endpoint,fix⟩
  have value (p : Space) (hp : χ (depth p) = 1) : I.endpoint p =
      ((pictureHeightShift f a (picture p)).1,depth p,(pictureHeightShift f a (picture p)).2) := by
    rw [endpoint]
    simp only [F,pictureHeightShift,hp,mul_one]
    rfl
  refine ⟨I,fixesCollars_of_compact_support hS hInt (fix 1),
    fun t p hp ↦ fix t p (fun h ↦ hp ((memS p).mp h).1),?_,?_⟩
  · intro p hp
    have hdepth : Continuous depth := continuous_snd.fst
    filter_upwards [hdepth.continuousAt.eventually (one _ (Or.inr (mem_image_of_mem _ hp)))] with u hu
    rw [value u hu]
    exact ⟨rfl,rfl⟩
  · intro x hx y hy eq
    let lift (u : ℝ × ℝ) : Space := (u.1,0,u.2)
    have he : I.endpoint (lift x) = I.endpoint (lift y) := by
      have zero := (one 0 (Or.inl rfl)).self_of_nhds
      rw [value (lift x) zero,value (lift y) zero]
      exact congrArg lift eq
    exact congrArg picture (I.leftInvOn_endpoint.injOn (show lift x ∈ slab from hx.2)
      (show lift y ∈ slab from hy.2) he)

/-- Sufficiently small picture-height perturbations keep the positive framing of a
specified blackboard piece. The assertion covers the full closed chart. -/
private theorem eventually_jacobian_pos_heightShift (P : SmoothPatch) {f : (ℝ × ℝ) → ℝ}
    (smooth : ContDiff ℝ ∞ f) :
    ∀ᶠ a in 𝓝 (0 : ℝ), P.IsBlackboard → ∀ p ∈ unitSquare,
      0 < projectedJacobian (fun u ↦ ((P.param u).1,(P.param u).2.1,
        (pictureHeightShift f a (picture (P.param u))).2)) p := by
  by_cases black : P.IsBlackboard
  · have sm := P.smooth.comp (contDiff_snd (E := ℝ))
    have good := black.eventually_pos (f := fun a u ↦ ((P.param u).1,(P.param u).2.1,
      (pictureHeightShift f a (picture (P.param u))).2)) (a := 0)
      (sm.fst.prodMk (sm.snd.fst.prodMk (sm.snd.snd.add
        (contDiff_fst.mul (smooth.comp (sm.fst.prodMk sm.snd.snd)))))) (by funext u; simp [pictureHeightShift,picture])
    exact good.mono fun _ h _ ↦ h
  · exact Eventually.of_forall fun _ h ↦ (black h).elim

/-- Small vertical bumps supported over the prescribed open region separate the
marked point heights on an isotopic representative and preserve all blackboard pieces. -/
theorem ColoredRibbonSurface.exists_separated_marked_heights {C : Type*} [Category* C]
    [MonoidalCategory C] [RightRigidCategory C] {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)
    {n : ℕ} (c : Fin n → ℝ × ℝ) (inj : Injective c) {U : Set (ℝ × ℝ)}
    (op : IsOpen U) (mem : ∀ i, c i ∈ U) (inside : ∀ x ∈ U, x.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ f : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧
      (∀ i, f =ᶠ[𝓝 (c i)] fun _ ↦ (i.val : ℝ)) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ (I : AmbientIsotopy) (hI : I.FixesCollars),
        let H := G.moved I hI
        H.isotopyClass = G.isotopyClass ∧ (∀ t p, picture p ∉ U → I.forward (t,p) = p) ∧
        (∀ p ∈ G.surface.support, ∀ᶠ u in 𝓝 p,
          picture (I.endpoint u) = pictureHeightShift f a (picture u) ∧ (I.endpoint u).2.1 = u.2.1) ∧
        InjOn (pictureHeightShift f a) (univ ×ˢ Icc (0 : ℝ) 1) ∧
        Injective (fun i ↦ (pictureHeightShift f a (c i)).2) ∧
        (∀ b, (G.surface.band b).IsBlackboard → (H.surface.band b).IsBlackboard) ∧
        (∀ j, (G.surface.annulus j).IsBlackboard → (H.surface.annulus j).IsBlackboard) ∧
        ∀ q, (G.surface.coupon q).IsBlackboard → (H.surface.coupon q).IsBlackboard := by
  obtain ⟨f,sm,hc,sub,flat,separated⟩ := exists_separating_height_profile c inj op mem
  refine ⟨f,sm,sub,flat,?_⟩
  have band := eventually_all.mpr fun b ↦ eventually_jacobian_pos_heightShift (G.surface.band b).toSmoothPatch sm
  have ann := eventually_all.mpr fun j ↦ eventually_jacobian_pos_heightShift (G.surface.annulus j).toSmoothPatch sm
  have coupon := eventually_all.mpr fun q ↦ eventually_jacobian_pos_heightShift (G.surface.coupon q).toSmoothPatch sm
  have geom := eventually_exists_pictureHeightShift_isotopy G.surface.isCompact sm hc (fun x h ↦ inside x (sub h))
  filter_upwards [(((geom.and band).and ann).and coupon).filter_mono nhdsWithin_le_nhds,separated]
    with a ⟨⟨⟨⟨I,hI,fix,eq,inject⟩,hb⟩,ha⟩,hq⟩ heights
  have patch (P : SmoothPatch) (hP : P.support ⊆ G.surface.support) (p : ℝ × ℝ) (hp : p ∈ unitSquare) :
      projectedJacobian (I.endpoint ∘ P.param) p = projectedJacobian (fun u ↦ ((P.param u).1,
        (P.param u).2.1,(pictureHeightShift f a (picture (P.param u))).2)) p := by
    let model u : Space := ((P.param u).1,(P.param u).2.1,(pictureHeightShift f a (picture (P.param u))).2)
    have same : EqOn (I.endpoint ∘ P.param) model unitSquare := by
      intro u hu
      obtain ⟨h,hd⟩ := (eq _ (hP ⟨u,hu,rfl⟩)).self_of_nhds
      have hx := congrArg Prod.fst h
      have hz := congrArg Prod.snd h
      exact Prod.ext hx (Prod.ext hd hz)
    have ud : UniqueDiffOn ℝ unitSquare := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
    have d : ContDiff ℝ ∞ model := P.smooth.fst.prodMk (P.smooth.snd.fst.prodMk
      (P.smooth.snd.snd.add (contDiff_const.mul (sm.comp (P.smooth.fst.prodMk P.smooth.snd.snd)))))
    have df := fderivWithin_congr' (𝕜 := ℝ) same hp
    rw [fderivWithin_eq_fderiv (ud p hp) ((I.contDiff_endpoint.comp P.smooth).differentiable (by decide) p),
      fderivWithin_eq_fderiv (ud p hp) (d.differentiable (by decide) p)] at df
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] Space ↦ pictureArea (picture (L (1,0))) (picture (L (0,1)))) df
  refine ⟨I,hI,G.moved_isotopyClass I hI,fun t p hp ↦ fix t p (fun hx ↦ hp (sub hx)),eq,inject,heights,?_,?_,?_⟩
  · intro b h p hp
    change 0 < projectedJacobian (I.endpoint ∘ (G.surface.band b).param) p
    rw [patch _ (fun _ hx ↦ Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hx⟩))) p hp]
    exact hb b h p hp
  · intro j h p hp
    change 0 < projectedJacobian (I.endpoint ∘ (G.surface.annulus j).param) p
    rw [patch _ (fun _ hx ↦ Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hx⟩))) p hp]
    exact ha j h p hp
  · intro q h p hp
    change 0 < projectedJacobian (I.endpoint ∘ (G.surface.coupon q).param) p
    rw [patch _ (fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨q,hx⟩)) p hp]
    exact hq q h p hp

end Turaev94.RibbonGraphs
