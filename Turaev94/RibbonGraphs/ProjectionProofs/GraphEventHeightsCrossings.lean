/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsOpenness
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsTransport
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsMap
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsIsotopy
import Turaev94.RibbonGraphs.ProjectionProofs.TransverseCrossings
import Turaev94.RibbonGraphs.ProjectionProofs.CoreMorse

/-!
# Making both branches of every crossing height-regular

A compactly supported vertical shear equals a linear tilt near every double
point and the identity on every coupon. A single small positive coefficient
makes both crossing velocities nonhorizontal and preserves the Morse condition.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter Function
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

private theorem eventually_increasing_shear {f : ℝ × ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ x z : ℝ, 0 < deriv (fun u ↦ u + a*f (x,u)) z := by
  let dy (v : ℝ × ℝ) := fderiv ℝ f v (0,1)
  have ct : Continuous dy := (sm.continuous_fderiv (by simp)).clm_apply continuous_const
  have small : ∀ᶠ a : ℝ in 𝓝 0, ∀ v ∈ tsupport f, 0 < 1 + a*dy v := by
    apply hc.eventually_forall_of_forall_eventually
    intro v _
    have c : Continuous (fun b : ℝ × (ℝ × ℝ) ↦ 1 + b.1*dy b.2) :=
      continuous_const.add (continuous_fst.mul (ct.comp continuous_snd))
    exact continuousAt_const.eventually_lt c.continuousAt (show (0 : ℝ) < 1+0*dy v by norm_num)
  filter_upwards [small] with a ha x z
  by_cases hit : (x,z) ∈ tsupport f
  · have dh := ((sm.differentiable (by decide) (x,z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))).const_mul a
    exact ((hasDerivAt_id z).add dh).deriv ▸ ha (x,z) hit
  · have eq : (fun u ↦ u + a*f (x,u)) =ᶠ[𝓝 z] id := by
      have ct : Continuous (fun u : ℝ ↦ (x,u)) := continuous_const.prodMk continuous_id
      filter_upwards [ct.continuousAt.eventually ((isClosed_tsupport f).isOpen_compl.mem_nhds hit)] with u hu
      simp [image_eq_zero_of_notMem_tsupport hu]
    simp [eq.deriv_eq]

/-- A collar-fixing isotopy makes every crossing height-regular, also when a
branch initially passes through the crossing at a nondegenerate extremum. -/
theorem exists_height_regular_crossings_of_morse (D : StandardProjection G)
    (morse : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      G.surface.InteriorParameter p ∧ deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0) :
    ∃ (H : ColoredRibbonSurface C s t) (_ : StandardProjection H), H.isotopyClass = G.isotopyClass ∧
      (∀ p : H.surface.CorePoint, (H.surface.tangent p).2 = 0 →
        H.surface.InteriorParameter p ∧ deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0) ∧
      ∀ p q, H.surface.Overcrossing p q → (H.surface.tangent p).2 ≠ 0 ∧ (H.surface.tangent q).2 ≠ 0 := by
  let P := G.surface
  let X := {pq : P.CorePoint × P.CorePoint | P.Overcrossing pq.1 pq.2}
  have finite : X.Finite := D.finite_overcrossings
  let B := (fun pq : P.CorePoint × P.CorePoint ↦ P.location pq.1) '' X
  let U := ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) \ ⋃ q, (D.frame q).rectangle
  have op : IsOpen U := (isOpen_univ.prod isOpen_Ioo).sdiff
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc.prod isClosed_Icc)
  have inside : B ⊆ U := by
    rintro _ ⟨⟨p,q⟩,hc,rfl⟩
    refine ⟨⟨mem_univ _,P.core_height_interior (D.interior_crossings p q hc).1⟩,?_⟩
    rintro hit
    obtain ⟨i,hi⟩ := mem_iUnion.mp hit
    exact Event.pointLocation_off_frame D (e := .crossing p q) trivial hc i hi
  obtain ⟨β,bs,compact,sub,one⟩ := exists_smooth_plateau (finite.image _).isCompact op inside
  let f (v : ℝ × ℝ) := β v * v.1
  have fs : ContDiff ℝ ∞ f := bs.mul contDiff_fst
  have supp : tsupport f ⊆ tsupport β := tsupport_mul_subset_left
  let b (r : P.Strand) := f ∘ P.projectedCore r
  have smooth (r) : ContDiff ℝ ∞ (b r) := fs.comp (P.contDiff_projectedCore r)
  have mor := P.eventually_interior_morse_height_add morse b smooth
  let hh (a : ℝ) (r : P.Strand) (v : ℝ) := P.heightFunction r v + a*b r v
  have slope (p : P.CorePoint) (mem : P.location p ∈ B) (a : ℝ) :
      deriv (hh a p.1) p.2.val = (P.tangent p).2 + a*(P.tangent p).1 := by
    have eq : b p.1 =ᶠ[𝓝 p.2.val] fun v ↦ (P.projectedCore p.1 v).1 := by
      filter_upwards [(P.contDiff_projectedCore p.1).continuous.continuousAt.eventually (one _ mem)] with v hv
      change β (P.projectedCore p.1 v) * _ = _
      rw [show β (P.projectedCore p.1 v) = 1 from hv,one_mul]
    have db := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
      ((P.contDiff_projectedCore p.1).differentiable (by decide) _).hasDerivAt).deriv
    have hd : HasDerivAt (P.heightFunction p.1) (deriv (P.heightFunction p.1) p.2.val) p.2.val :=
      ((P.contDiff_projectedCore p.1).snd.differentiable (by decide) _).hasDerivAt
    exact (hd.add (((smooth p.1).differentiable (by decide) _).hasDerivAt.const_mul a)).deriv.trans
      (congrArg₂ (· + ·) (P.deriv_heightFunction p) (congrArg (a * ·) (eq.deriv_eq.trans db)))
  have tilts (p : P.CorePoint) (mem : P.location p ∈ B) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), deriv (hh a p.1) p.2.val ≠ 0 := by
    simp only [slope p mem]
    by_cases hz : (P.tangent p).2 = 0
    · have hx : (P.tangent p).1 ≠ 0 := fun zero ↦ D.regular p (Prod.ext zero hz)
      filter_upwards [self_mem_nhdsWithin] with a ha
      simpa only [hz,zero_add] using mul_ne_zero (ne_of_gt ha) hx
    · have c : Continuous (fun a : ℝ ↦ (P.tangent p).2 + a*(P.tangent p).1) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (c.continuousAt.eventually_ne (by simpa using hz)).filter_mono nhdsWithin_le_nhds
  let : Finite X := finite.to_subtype
  have reg := eventually_all.mpr fun v : X ↦
    let m : P.location v.val.1 ∈ B := ⟨v.val,v.property,rfl⟩
    (tilts v.val.1 m).and (tilts v.val.2 (v.property.1 ▸ m))
  have inc := eventually_increasing_shear fs (compact.of_isClosed_subset (isClosed_tsupport _) supp)
  obtain ⟨a,⟨good,pos⟩,regular⟩ := (((mor.and inc).filter_mono nhdsWithin_le_nhds).and reg).exists
  let h (x z : ℝ) := z + a*f (x,z)
  have sm : ContDiff ℝ ∞ (uncurry h) := contDiff_snd.add (contDiff_const.mul fs)
  obtain ⟨δ,hδ,col⟩ := exists_collar_width (compact.image continuous_snd)
    (fun _ ⟨v,hv,he⟩ ↦ he ▸ (sub hv).1.2)
  have fixed {v : ℝ × ℝ} (out : v ∉ U) : h v.1 v.2 = v.2 := by
    simp [h,image_eq_zero_of_notMem_tsupport (show v ∉ tsupport f from fun hv ↦ out (sub (supp hv)))]
  obtain ⟨I,fix,endp⟩ := exists_ambientIsotopy_of_increasing_height h sm pos hδ (by
    intro x z hz
    have no : (x,z) ∉ tsupport f := fun hx ↦
      let hz' := col z (mem_image_of_mem Prod.snd (supp hx))
      hz.elim hz'.1.not_ge hz'.2.not_ge
    simp [h,image_eq_zero_of_notMem_tsupport no])
  obtain ⟨E,_,cross⟩ := D.exists_movedVerticalProjection I fix h sm pos endp (fun _ ↦ id)
    (fun _ ↦ strictMono_id) (fun _ ↦ continuous_id) (fun q v hv ↦ fixed (fun hu ↦ hu.2 (mem_iUnion.mpr ⟨q,hv⟩)))
  let H := G.moved I fix
  let e := P.movedCorePoints I fix
  have height (r : P.Strand) : H.surface.heightFunction r = hh a r :=
    funext fun u ↦ congrArg Prod.snd (P.moved_projectedCore_vertical I fix endp r u)
  have dz (p : P.CorePoint) : (H.surface.tangent (e p)).2 = deriv (hh a p.1) p.2.val := by
    obtain ⟨b | i,u⟩ := p
    · exact (H.surface.deriv_heightFunction (e ⟨.inl b,u⟩)).symm.trans (congrArg (fun f ↦ deriv f u.val) (height _))
    · exact (H.surface.deriv_heightFunction (e ⟨.inr i,u⟩)).symm.trans (congrArg (fun f ↦ deriv f u.val) (height _))
  refine ⟨H,E,G.moved_isotopyClass I fix,?_,?_⟩
  · intro v hz
    obtain ⟨p,rfl⟩ := e.surjective v
    have ok := good p ((dz p).symm.trans hz)
    have hn : deriv (deriv (H.surface.heightFunction p.1)) p.2.val ≠ 0 := by
      rw [height p.1]
      exact ok.2
    obtain ⟨b | i,u⟩ := p <;> exact ⟨ok.1,hn⟩
  · intro p q hc
    obtain ⟨p,rfl⟩ := e.surjective p
    obtain ⟨q,rfl⟩ := e.surjective q
    rw [dz,dz]
    exact regular ⟨(p,q),(cross p q).mp hc⟩

end Turaev94.RibbonGraphs.StandardProjection
