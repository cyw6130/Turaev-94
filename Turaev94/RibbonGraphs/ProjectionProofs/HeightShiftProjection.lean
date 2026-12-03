/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.HeightCriticalStability
import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Standard projections after local height translations

A localized height displacement can be made relative to the coupon frames. When
the marked set includes every critical point and crossing, one isotopy preserves
the standard projection, all critical parameters and the crossing locations up to
the same injective change of picture coordinates.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function CategoryTheory
open scoped Topology

theorem RibbonSurface.moved_coreCurve {k l : ℕ} (G : RibbonSurface k l) (I : AmbientIsotopy)
    (fix : I.FixesCollars) (r : G.Strand) : (G.moved I fix).coreCurve r = I.endpoint ∘ G.coreCurve r := by
  cases r <;> rfl

/-- The band or angular parameter of a moved core is the parameter of its original chart. -/
def RibbonSurface.movedCorePoints {k l : ℕ} (G : RibbonSurface k l) (I : AmbientIsotopy)
    (fix : I.FixesCollars) : G.CorePoint ≃ (G.moved I fix).CorePoint where
  toFun
    | ⟨.inl b,u⟩ => ⟨.inl b,u⟩
    | ⟨.inr j,u⟩ => ⟨.inr j,u⟩
  invFun
    | ⟨.inl b,u⟩ => ⟨.inl b,u⟩
    | ⟨.inr j,u⟩ => ⟨.inr j,u⟩
  left_inv := by rintro ⟨b | j,u⟩ <;> rfl
  right_inv := by rintro ⟨b | j,u⟩ <;> rfl

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

private theorem flat_moved_of_fixed (D : StandardProjection G) (I : AmbientIsotopy) (fix : I.FixesCollars)
    (q : Fin G.surface.coupons) (idQ : EqOn I.endpoint id (G.surface.coupon q).support) :
    (D.frame q).Realizes ((G.moved I fix).surface.coupon q) := by
  let Q := (G.surface.coupon q).toSmoothPatch
  let hs := G.surface.coupon_support_subset_slab q
  have same {K : Set Space} (sub : K ⊆ Q.support) : I.endpoint '' K = K := by
    simpa using (idQ.mono sub).image_eq
  refine ⟨(Q.moved_support I hs).trans ((same Subset.rfl).trans (D.flat q).1),fun e ↦ ?_⟩
  exact (Q.moved_base I hs e).trans ((same (Q.base_subset_support e)).trans ((D.flat q).2 e))

/-- Move finitely many marked picture points to distinct heights while retaining an
actual standard projection. The open region must avoid the coupon rectangles and
contain the marked locations of all crossings and height critical points. -/
theorem exists_standardProjection_separating_heights (D : StandardProjection G)
    {n : ℕ} (c : Fin n → ℝ × ℝ) (inj : Injective c) {U : Set (ℝ × ℝ)}
    (op : IsOpen U) (mem : ∀ i, c i ∈ U) (inside : ∀ x ∈ U, x.2 ∈ Ioo (0 : ℝ) 1)
    (off : ∀ q, Disjoint U (D.frame q).rectangle)
    (crit : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 → G.surface.location p ∈ range c)
    (cross : ∀ p q, G.surface.Overcrossing p q → G.surface.location p ∈ range c) :
    ∃ (I : AmbientIsotopy) (fix : I.FixesCollars) (E : StandardProjection (G.moved I fix))
      (m : (ℝ × ℝ) → ℝ × ℝ), let e := G.surface.movedCorePoints I fix
      E.frame = D.frame ∧ (G.moved I fix).isotopyClass = G.isotopyClass ∧
      (∀ t p, picture p ∉ U → I.forward (t,p) = p) ∧ Injective (fun i ↦ (m (c i)).2) ∧
      (∀ p : G.surface.CorePoint, (G.moved I fix).surface.location (e p) = m (G.surface.location p)) ∧
      (∀ p q : G.surface.CorePoint, (G.moved I fix).surface.Overcrossing (e p) (e q) ↔ G.surface.Overcrossing p q) ∧
      (∀ p : G.surface.CorePoint, ((G.moved I fix).surface.tangent (e p)).2 = 0 ↔ (G.surface.tangent p).2 = 0) ∧
      ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
        let u := p.2.val
        let h := G.surface.heightFunction p.1
        let k := (G.moved I fix).surface.heightFunction p.1
        (IsLocalMin k u ↔ IsLocalMin h u) ∧ (IsLocalMax k u ↔ IsLocalMax h u) ∧
          deriv (deriv k) u = deriv (deriv h) u := by
  let P := G.surface
  obtain ⟨f,sm,sub,plateau,good⟩ := G.exists_separated_marked_heights c inj op mem inside
  have flat (p : P.CorePoint) (hp : (P.tangent p).2 = 0) :
      ∃ v, f =ᶠ[𝓝 (P.location p)] fun _ ↦ v := by
    obtain ⟨i,he⟩ := crit p hp
    exact ⟨_,he ▸ plateau i⟩
  obtain ⟨a,⟨I,hI,classEq,fixed,germ,inject,heights,hb,ha,hq⟩,critical⟩ :=
    (good.and ((P.eventually_shiftedCoreHeight_critical_iff sm flat).filter_mono nhdsWithin_le_nhds)).exists
  let H := G.moved I hI
  let m := pictureHeightShift f a
  let e := P.movedCorePoints I hI
  have tangent (p : P.CorePoint) : H.surface.tangent (e p) = deriv (H.surface.projectedCore p.1) p.2.val := by
    obtain ⟨b | j,u⟩ := p <;> rfl
  have core (p : P.CorePoint) :
      H.surface.projectedCore p.1 =ᶠ[𝓝 p.2.val] m ∘ P.projectedCore p.1 := by
    have h := (P.contDiff_coreCurve p.1).continuous.continuousAt.eventually (germ _ (P.core_mem_support p))
    filter_upwards [h] with u hu
    change picture ((P.moved I hI).coreCurve p.1 u) = _
    rw [P.moved_coreCurve]
    exact hu.1
  have loc (p : P.CorePoint) : H.surface.location (e p) = m (P.location p) := by
    have he : H.surface.location (e p) = H.surface.projectedCore p.1 p.2.val := by
      obtain ⟨b | j,u⟩ := p <;> rfl
    exact he.trans (core p).self_of_nhds
  have depth (p : P.CorePoint) : H.surface.depthCoord (e p) = P.depthCoord p := by
    have he : H.surface.depthCoord (e p) = (I.endpoint (P.coreCurve p.1 p.2.val)).2.1 := by
      obtain ⟨b | j,u⟩ := p <;> rfl
    exact he.trans (germ _ (P.core_mem_support p)).self_of_nhds.2
  have slabMem (p : P.CorePoint) : P.location p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ _,P.in_slab _ (P.core_mem_support p)⟩
  have sameLoc (p q : P.CorePoint) : H.surface.location (e p) = H.surface.location (e q) ↔ P.location p = P.location q :=
    ⟨fun he ↦ inject (slabMem p) (slabMem q) ((loc p).symm.trans (he.trans (loc q))),
      fun he ↦ (loc p).trans ((congrArg m he).trans (loc q).symm)⟩
  have sameCross (p q : P.CorePoint) : H.surface.Overcrossing (e p) (e q) ↔ P.Overcrossing p q := by
    simp only [RibbonSurface.Overcrossing,sameLoc,depth]
  have heightGerm (p : P.CorePoint) : H.surface.heightFunction p.1 =ᶠ[𝓝 p.2.val] P.shiftedCoreHeight f a p.1 :=
    (core p).mono fun _ h ↦ congrArg Prod.snd h
  have dz (p : P.CorePoint) : (H.surface.tangent (e p)).2 = 0 ↔ (P.tangent p).2 = 0 := by
    have d : (H.surface.tangent (e p)).2 = deriv (H.surface.heightFunction p.1) p.2.val := by
      obtain ⟨b | j,u⟩ := p <;> exact (H.surface.deriv_heightFunction (e _)).symm
    rw [d,(heightGerm p).deriv_eq]
    exact critical p
  have vx (p : P.CorePoint) : (H.surface.tangent (e p)).1 = (P.tangent p).1 := by
    have X : (fun u ↦ (H.surface.projectedCore p.1 u).1) =ᶠ[𝓝 p.2.val]
        (fun u ↦ (P.projectedCore p.1 u).1) := by
      filter_upwards [core p] with u hu
      have hx := congrArg Prod.fst hu
      exact hx
    have derivX (g : ℝ → ℝ × ℝ) (hg : DifferentiableAt ℝ g p.2.val) :
        deriv (fun u ↦ (g u).1) p.2.val = (deriv g p.2.val).1 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val hg.hasDerivAt).deriv
    rw [tangent]
    exact (derivX _ ((H.surface.contDiff_projectedCore p.1).differentiable (by decide) _)).symm.trans
      (X.deriv_eq.trans (derivX _ ((P.contDiff_projectedCore p.1).differentiable (by decide) _)))
  have vel (p : P.CorePoint) (hit : P.location p ∈ range c) : H.surface.tangent (e p) = P.tangent p := by
    obtain ⟨i,hi⟩ := hit
    have near := (P.contDiff_projectedCore p.1).continuous.continuousAt.eventually (hi ▸ plateau i)
    have eq : H.surface.projectedCore p.1 =ᶠ[𝓝 p.2.val]
        fun u ↦ P.projectedCore p.1 u + (0,a * (i.val : ℝ)) := by
      filter_upwards [core p,near] with u hu hf
      rw [hu]
      exact Prod.ext (add_zero _).symm (congrArg (fun v ↦ (P.projectedCore p.1 u).2 + a*v) hf)
    rw [tangent]
    exact eq.deriv_eq.trans (deriv_add_const _)
  have misses q : ∀ v ∈ (D.frame q).rectangle, v ∉ U := fun _ hv hu ↦ disjoint_left.mp (off q) hu hv
  let E : StandardProjection H := {
    frame := D.frame
    flat := fun q ↦ flat_moved_of_fixed D I hI q fun x hx ↦ fixed 1 x (misses q _ (((D.flat q).1 ▸ hx).1))
    disjoint_frames := D.disjoint_frames
    band_blackboard := fun b ↦ hb b (D.band_blackboard b)
    annulus_blackboard := fun j ↦ ha j (D.annulus_blackboard j)
    coupon_blackboard := fun q ↦ hq q (D.coupon_blackboard q)
    regular := by
      intro p he
      obtain ⟨p,rfl⟩ := e.surjective p
      exact D.regular p (Prod.ext ((vx p).symm.trans (congrArg Prod.fst he)) ((dz p).mp (congrArg Prod.snd he)))
    separated_depth := fun _ _ h he ↦ H.surface.depthCoord_ne_of_location_eq h he
    double_points := by
      rintro p q r h he
      obtain ⟨p,rfl⟩ := e.surjective p
      obtain ⟨q,rfl⟩ := e.surjective q
      obtain ⟨r,rfl⟩ := e.surjective r
      exact (D.double_points p q r ((sameCross p q).mp h) ((sameLoc r p).mp he)).imp (congrArg e) (congrArg e)
    transverse := by
      intro p q h
      obtain ⟨p,rfl⟩ := e.surjective p
      obtain ⟨q,rfl⟩ := e.surjective q
      have old := (sameCross p q).mp h
      have mark := cross p q old
      rw [vel p mark,vel q (old.1 ▸ mark)]
      exact D.transverse p q old
    interior_crossings := by
      intro p q hc
      obtain ⟨p,rfl⟩ := e.surjective p
      obtain ⟨q,rfl⟩ := e.surjective q
      have interior (v : P.CorePoint) : H.surface.InteriorParameter (e v) ↔ P.InteriorParameter v := by
        obtain ⟨b | j,u⟩ := v <;> rfl
      exact ((interior p).and (interior q)).mpr (D.interior_crossings p q ((sameCross p q).mp hc))
    coupon_contacts := by
      intro p q
      obtain ⟨p,rfl⟩ := e.surjective p
      have attached : H.surface.AttachedAt (e p) q ↔ P.AttachedAt p q := by obtain ⟨b | j,u⟩ := p <;> rfl
      have fixedRect (v : ℝ × ℝ) (hv : v ∈ (D.frame q).rectangle) : m v = v := by
        have zero := image_eq_zero_of_notMem_tsupport (fun hx ↦ misses q v hv (sub hx))
        simp [m,pictureHeightShift,zero]
      rw [loc,attached]
      apply Iff.trans _ (D.coupon_contacts p q)
      constructor
      · intro memRect
        have hs : m (P.location p) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
          ⟨mem_univ _,congrArg Prod.snd (loc p) ▸ H.surface.in_slab _ (H.surface.core_mem_support (e p))⟩
        have he := inject (slabMem p) hs (fixedRect _ memRect).symm
        exact he ▸ memRect
      · intro hp
        rwa [fixedRect _ hp] }
  refine ⟨I,hI,E,m,rfl,classEq,fixed,heights,loc,sameCross,dz,?_⟩
  intro p hp
  obtain ⟨v,hv⟩ := flat p hp
  have hg := heightGerm p
  dsimp only
  change (IsLocalMin (H.surface.heightFunction p.1) _ ↔ _) ∧ _
  rw [hg.isLocalMin_iff,hg.isLocalMax_iff,hg.deriv.deriv_eq]
  exact P.shiftedCoreHeight_extrema_of_locally_constant a p hv

end StandardProjection

end Turaev94.RibbonGraphs
