/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.SlideBand
public import Turaev94.KirbyCalculus.ColoredPresentation
import Turaev94.KirbyCalculus.InvarianceProofs.FramedUnion
import Turaev94.KirbyCalculus.InvarianceProofs.SlabPosition
import Turaev94.KirbyCalculus.InvarianceProofs.AdjoinFramedAnnuli

/-!
# The two colored ribbons along a slide's stationary component

Split the push-off annulus into disjoint collars at its two boundaries.
A single ambient motion carries both ribbons into the slab while fixing
the old graph. The two outside edges are exactly the stationary and
parallel cores specified by the slide.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs StandardProjection Set Function
open scoped ContDiff

private noncomputable def collarCoordinate (i : Fin 2) (y : ℝ) : ℝ := (3*(i.val:ℝ)+y)/4

private theorem collarCoordinate_mem (i : Fin 2) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    collarCoordinate i y ∈ Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [collarCoordinate] <;> rcases hy with ⟨_,_⟩ <;> constructor <;> linarith

private noncomputable def collarAnnulus (A : Annulus) (i : Fin 2) (direction : Bool) : Annulus := by
  let f (p : ℝ × ℝ) := (p.1,collarCoordinate i p.2)
  have sm : ContDiff ℝ ∞ f := by dsimp [f,collarCoordinate]; fun_prop
  have inj : Injective f := by
    intro p q e
    have eq := congrArg Prod.snd e
    change (3*(i.val:ℝ)+p.2)/4 = (3*(i.val:ℝ)+q.2)/4 at eq
    have x := congrArg Prod.fst e
    exact Prod.ext x (by linarith)
  refine {
    param := A.param ∘ f
    smooth := A.smooth.comp sm
    immersion := ?_
    periodic := fun y hy ↦ A.periodic _ (collarCoordinate_mem i hy)
    embedding := fun p hp q hq e ↦ inj (A.embedding (x₁ := f p) (x₂ := f q) ⟨hp.1,collarCoordinate_mem i hp.2⟩
      ⟨hq.1,collarCoordinate_mem i hq.2⟩ e)
    increasing := direction}
  intro p hp
  have df : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((4:ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simpa only [f,collarCoordinate,div_eq_inv_mul,Pi.smul_apply,smul_eq_mul] using
      (hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_add (3*(i.val:ℝ))).const_smul (4:ℝ)⁻¹))
  rw [fderiv_comp p (A.smooth.differentiable (by simp) _) df.differentiableAt,df.fderiv]
  apply (A.immersion (f p) ⟨hp.1,collarCoordinate_mem i hp.2⟩).comp
  intro v w e
  have eq := congrArg Prod.snd e
  change (4:ℝ)⁻¹ * v.2 = 4⁻¹ * w.2 at eq
  have first := congrArg Prod.fst e
  exact Prod.ext first (mul_left_cancel₀ (by norm_num) eq)

private theorem collarAnnulus_subset (A : Annulus) (i : Fin 2) (direction : Bool) :
    (collarAnnulus A i direction).support ⊆ A.support := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨(p.1,collarCoordinate i p.2),⟨hp.1,collarCoordinate_mem i hp.2⟩,rfl⟩

private theorem collarAnnulus_disjoint (A : Annulus) (direction : Fin 2 → Bool) :
    Pairwise (fun i j ↦ Disjoint (collarAnnulus A i (direction i)).support (collarAnnulus A j (direction j)).support) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
  let u := collarCoordinate i p.2
  let v := collarCoordinate j q.2
  have hu : u ∈ Icc (0:ℝ) 1 := collarCoordinate_mem i hp.2
  have hv : v ∈ Icc (0:ℝ) 1 := collarCoordinate_mem j hq.2
  obtain ⟨a,ha,ea⟩ := (A.periodic u hu).exists_mem_Ico₀ zero_lt_one p.1
  obtain ⟨b,hb,eb⟩ := (A.periodic v hv).exists_mem_Ico₀ zero_lt_one q.1
  have eq : A.param (p.1,u) = A.param (q.1,v) := e.symm
  have rad := congrArg Prod.snd (A.embedding ⟨ha,hu⟩ ⟨hb,hv⟩ (ea.symm.trans (eq.trans eb)))
  change (3*(i.val:ℝ)+p.2)/4 = (3*(j.val:ℝ)+q.2)/4 at rad
  have ep := hp.2
  have eq' := hq.2
  fin_cases i <;> fin_cases j <;> norm_num at rad ne <;> rcases ep with ⟨_,_⟩ <;> rcases eq' with ⟨_,_⟩ <;> linarith

namespace HandleSlide

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

/-- The physical parallel cable has a colored sliced drawing for every
choice of its two colors. Outside edges recover the two incoming curves.
Both collars and the old graph use the same ambient placement. -/
theorem exists_sliced_parallel (h : HandleSlide P Q) (color : Fin 2 → C)
    (slice : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (J : SpaceIsotopy) (G : ColoredRibbonSurface C [] []) (parts : AdjoinedAnnuli P.graph G 2)
      (H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (d : D.SlicedProjection),
      d.realization = G.isotopyClass ∧ (∀ t x, x ∈ P.graph.surface.support → J.forward (t,x) = x) ∧
      (∀ i, let a := parts.annuli (.inr i)
        G.annulusColor a = color i ∧ (G.surface.annulus a).increasing = (if i = 0 then true else h.sameDirection) ∧
        (∀ u, (G.surface.annulus a).param u = J.forward (1,h.annulus.param (u.1,(3*(i.val:ℝ)+u.2)/4))) ∧
        ∀ k, k ≠ h.stationary → Disjoint (G.surface.annulus a).support
          ((fun x ↦ J.forward (1,x)) '' range (P.link.curve k))) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (G.surface.annulus (parts.annuli (.inr 0))).param (t,0) =
        J.forward (1,P.link.curve h.stationary (2*Real.pi*t))) ∧
      ∀ t ∈ Icc (0:ℝ) 1, (G.surface.annulus (parts.annuli (.inr 1))).param (t,1) =
        J.forward (1,h.parallel.curve 1 (2*Real.pi*t)) := by
  let dir (i : Fin 2) := if i = 0 then true else h.sameDirection
  let A i := collarAnnulus h.annulus i (dir i)
  obtain ⟨J,fix,_,inside⟩ := P.exists_isotopy_into_openSlab _ h.annulus.isCompact_support
  let f (p : Space) := J.forward (1,p)
  have inj : Injective f := (show LeftInverse (fun p ↦ J.backward (1,p)) f from J.left_inv 1 ⟨zero_le_one,le_rfl⟩).injective
  have supp i : (J.mapAnnulus (A i)).support = f '' (A i).support := (image_image f (A i).param unitSquare).symm
  have sub i : (A i).support ⊆ h.annulus.support := collarAnnulus_subset ..
  obtain ⟨G,parts,charts⟩ := AdjoinedAnnuli.exists_union P.graph (fun i ↦ J.mapAnnulus (A i)) color
    (fun i j ne ↦ by
      dsimp only
      rw [supp,supp]
      exact disjoint_image_of_injective inj (collarAnnulus_disjoint h.annulus dir ne))
    (fun i ↦ by
      rw [supp,disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ hg
      have eq : f (f x) = f x := fix 1 _ hg
      exact disjoint_left.mp h.annulus_graph (sub i hx) (inj eq ▸ hg))
    (fun i p hp ↦ by
      rw [supp] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      exact inside x (sub i hx))
  obtain ⟨H,D,d,eq⟩ := slice G
  refine ⟨J,G,parts,H,D,d,eq,fix,fun i ↦ ?_,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · dsimp only
    rw [(charts i).1]
    refine ⟨(charts i).2,rfl,fun _ ↦ rfl,fun k hk ↦ ?_⟩
    rw [supp]
    exact disjoint_image_of_injective inj ((h.annulus_disjoint k hk).mono_left (sub i))
  · rw [(charts 0).1]
    change f (h.annulus.param (t,collarCoordinate 0 0)) = _
    rw [show collarCoordinate 0 0 = 0 by norm_num [collarCoordinate],h.inner t ht,h.original]
  · rw [(charts 1).1]
    change f (h.annulus.param (t,collarCoordinate 1 1)) = _
    rw [show collarCoordinate 1 1 = 1 by norm_num [collarCoordinate],h.outer t ht]

end HandleSlide
end Turaev94.KirbyCalculus
