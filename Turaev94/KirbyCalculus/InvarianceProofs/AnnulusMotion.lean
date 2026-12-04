/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusPushApart
public import Turaev94.KirbyCalculus.InvarianceProofs.SupportedMotion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Ambient extension of a smooth family of annular charts

Two derivatives of the spatial chart are independent even at the radial
boundary. A linear left inverse gives a pair of local coordinates, unique
modulo angular translation. Extend each small change of the whole ribbon in
these coordinates and glue the extensions by a partition of unity.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Annulus

open KirbyCalculus Set Function Filter Topology
open scoped ContDiff Manifold

private abbrev Plane := ℝ × ℝ
private abbrev Level := Icc (0 : ℝ) 1

private theorem exists_local_coordinates (A : Annulus) {p : Plane} (hp : p ∈ unitSquare) :
    ∃ (U : Set Space) (c : Space → Plane), IsOpen U ∧ A.param p ∈ U ∧ ContDiffOn ℝ ∞ c U ∧
      ∀ x ∈ unitSquare, A.param x ∈ U → ∃ k : ℤ, c (A.param x) = (x.1 + k • (1 : ℝ),x.2) := by
  let D := fderiv ℝ A.param p
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (A.immersion p hp))
  let P := l.toContinuousLinearMap
  let f := P ∘ A.param
  have hf : ContDiff ℝ ∞ f := P.contDiff.comp A.smooth
  have idD : fderiv ℝ f p = ContinuousLinearMap.id ℝ Plane := by
    rw [fderiv_comp p P.differentiableAt (A.smooth.differentiable (by simp) p),P.fderiv]
    exact ContinuousLinearMap.ext (LinearMap.congr_fun hl)
  have de : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap p :=
    by
      change HasFDerivAt f (ContinuousLinearMap.id ℝ Plane) p
      rw [← idD]
      exact (hf.differentiable (by simp) p).hasFDerivAt
  let H := hf.contDiffAt.toOpenPartialHomeomorph f de (by simp)
  have src : p ∈ H.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source de (by simp)
  let V := H.source ∩ {y | (fderiv ℝ f y).IsInvertible}
  have op : IsOpen V := H.open_source.inter <| ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hf.continuous_fderiv (by simp))
  have vp : p ∈ V := ⟨src,⟨ContinuousLinearEquiv.refl ℝ _,idD.symm⟩⟩
  let shift (k : ℤ) (x : Plane) := (x.1 + k • (1 : ℝ),x.2)
  let W := ⋃ k : ℤ, shift k ⁻¹' V
  have openW : IsOpen W := isOpen_iUnion fun k ↦ op.preimage (by unfold shift; fun_prop)
  let bad := A.param '' (unitSquare \ W)
  have closed : IsClosed bad := (((isCompact_Icc.prod isCompact_Icc).diff openW).image A.smooth.continuous).isClosed
  have notBad : A.param p ∉ bad := by
    rintro ⟨x,hx,he⟩
    obtain ⟨k,eq⟩ := A.exists_angular_shift_of_param_eq hp hx.1 he
    exact hx.2 (mem_iUnion.mpr ⟨k,show shift k x ∈ V from (show shift k x = p from eq).symm ▸ vp⟩)
  let U := badᶜ ∩ P ⁻¹' (H '' V)
  refine ⟨U,H.symm ∘ P,closed.isOpen_compl.inter ((H.isOpen_image_of_subset_source op inter_subset_left).preimage
    P.continuous),⟨notBad,p,vp,rfl⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := hx.2
    have inv : H.symm (P x) = y := eq ▸ H.left_inv hy.1
    obtain ⟨e,he⟩ := hy.2
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.comp x _ P.contDiff.contDiffAt
    apply H.contDiffAt_symm (eq ▸ H.map_source hy.1) (f₀' := e)
    · rw [inv,he]
      exact (hf.differentiable (by simp) y).hasFDerivAt
    · exact hf.contDiffAt
  · intro y hy hU
    have hw : y ∈ W := by_contra fun no ↦ hU.1 ⟨y,⟨hy,no⟩,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw
    have val : A.param (shift k y) = A.param y := (A.periodic _ hy.2).zsmul k _
    exact ⟨k,(congrArg (H.symm ∘ P) val).symm.trans (H.left_inv hk.1)⟩

/-- Extend an isotopy of embedded parametrized annuli into space, supported
in any open set containing their tracks. The endpoint acts on all points of
the closed parameter square. -/
theorem exists_isotopy_of_annulus_family (A : Icc (0 : ℝ) 1 → Annulus) (F : ℝ × (ℝ × ℝ) → Space)
    (sm : ContDiff ℝ ∞ F) (chart : ∀ (w : Icc (0 : ℝ) 1) x, F (w,x) = (A w).param x) {U : Set Space}
    (openU : IsOpen U) (sub : ∀ r, (A r).support ⊆ U) (r v : Icc (0 : ℝ) 1) :
    ∃ I : SpaceIsotopy, (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, I.forward (t,x) = x) ∧
      ∀ x ∈ unitSquare, I.forward (1,(A r).param x) = (A v).param x := by
  let X (w : Level) (s : unitSquare) := (A w).param s.val
  have ext : SpaceIsotopy.HasLocalExtensions X U := by
    intro u
    obtain ⟨R,all⟩ := (A u).isCompact_support.isBounded.subset_ball (0 : Space)
    let O := U ∩ Metric.ball (0 : Space) R
    have ho : IsOpen O := openU.inter Metric.isOpen_ball
    let T (z : ℝ × Space) := {v : Space | (z.2 ∉ O → v = 0) ∧
      ∀ (w : Level) (s : unitSquare), w.val = z.1 → X u s = z.2 → v = X w s}
    have convex (z) : Convex ℝ (T z) := by
      intro x hx y hy a b _ _ sum
      constructor
      · intro he
        simp [hx.1 he,hy.1 he]
      · intro w s hw hs
        rw [hx.2 w s hw hs,hy.2 w s hw hs,← add_smul,sum,one_smul]
    obtain ⟨G,value⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      (𝓘(ℝ,ℝ × Space)) (n := (⊤ : ℕ∞)) convex (fun z ↦ by
        by_cases onA : z.2 ∈ (A u).support
        · obtain ⟨p,hp,eq⟩ := onA
          obtain ⟨V,c,hV,hit,smooth,loc⟩ := (A u).exists_local_coordinates hp
          let W := (Prod.snd : ℝ × Space → Space) ⁻¹' (V ∩ O)
          have op : IsOpen W := (hV.inter ho).preimage continuous_snd
          have inside : (A u).param p ∈ (A u).support := ⟨p,hp,rfl⟩
          have hz : z ∈ W := by
            change z.2 ∈ V ∩ O
            exact eq ▸ (show (A u).param p ∈ V ∩ O from ⟨hit,sub u inside,all inside⟩)
          refine ⟨W,op.mem_nhds hz,fun y ↦ F (y.1,c y.2),?_,?_⟩
          · exact (sm.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
              (smooth.comp contDiff_snd.contDiffOn (show MapsTo Prod.snd W V from fun _ h ↦ h.1)))).contMDiffOn
          · intro y hy
            refine ⟨fun no ↦ (no hy.2).elim,fun w t hw ht ↦ ?_⟩
            change (A u).param t = y.2 at ht
            have hVt : (A u).param t ∈ V := ht.symm ▸ (show y.2 ∈ V from hy.1)
            obtain ⟨k,hk⟩ := loc t t.property hVt
            dsimp only
            rw [← hw,← ht,chart,hk]
            exact ((A w).periodic _ t.property.2).zsmul k _
        · let W := (Prod.snd : ℝ × Space → Space) ⁻¹' (A u).supportᶜ
          have op : IsOpen W := (A u).isCompact_support.isClosed.isOpen_compl.preimage continuous_snd
          exact ⟨W,op.mem_nhds onA,fun _ ↦ 0,contMDiffOn_const,fun y hy ↦
            ⟨fun _ ↦ rfl,fun _ s _ hs ↦ (hy ⟨s,s.property,hs⟩).elim⟩⟩)
    exact ⟨G,Metric.closedBall 0 R,G.contMDiff.contDiff,isCompact_closedBall _ _,
      fun t p no ↦ (value (t,p)).1 fun hp ↦ no ⟨hp.1,Metric.ball_subset_closedBall hp.2⟩,
      fun w s ↦ (value _).2 w s rfl rfl⟩
  obtain ⟨I,fixed,equal⟩ := SpaceIsotopy.exists_of_local_extensions ext r v
  exact ⟨I,fixed,fun x hx ↦ equal ⟨x,hx⟩⟩

end Turaev94.RibbonGraphs.Annulus
