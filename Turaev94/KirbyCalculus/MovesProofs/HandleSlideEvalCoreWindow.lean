/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalModels
public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideEvalSaddle
import all Turaev94.KirbyCalculus.MovesProofs.SpaceImage

/-!
# Relative core surgery in the common colored slab models

Deform the moving and parallel cores on the incoming side, and the slid core
on the outgoing side, by actual slab ambient isotopies. All other ribbons,
including the entire stationary ribbon, are fixed pointwise throughout.
The resulting core pictures agree off the central disk of the placed pants.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.HandleSlide

open CategoryTheory Set Function RibbonGraphs
open scoped ContDiff

private def supportedAmbient (J : SpaceIsotopy) {U : Set Space}
    (interior : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (fix : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, J.forward (v,x) = x) : AmbientIsotopy where
  forward := J.forward
  backward := J.backward
  smooth := J.smooth
  smooth_inv := J.smooth_inv
  maps_slab t ht x hx := by
    by_contra outside
    have stay := fix t ht (J.forward (t,x)) (fun h ↦ outside (Ioo_subset_Icc_self (interior _ h)))
    have inj : Injective (fun z ↦ J.forward (t,z)) := (show LeftInverse (fun z ↦ J.backward (t,z)) (fun z ↦ J.forward (t,z)) from J.left_inv t ht).injective
    have eq : J.forward (t,x) = x := inj stay
    change J.forward (t,x) ∉ slab at outside
    rw [eq] at outside
    exact outside hx
  inv_maps_slab t ht x hx := by
    by_contra outside
    have stay := fix t ht (J.backward (t,x)) (fun h ↦ outside (Ioo_subset_Icc_self (interior _ h)))
    rw [J.right_inv t ht x] at stay
    change J.backward (t,x) ∉ slab at outside
    rw [← stay] at outside
    exact outside hx
  left_inv t ht x _ := J.left_inv t ht x
  right_inv t ht x _ := J.right_inv t ht x
  start x _ := J.start x
  fixed t ht x edge := fix t ht x (fun h ↦
    edge.elim (fun e ↦ (interior _ h).1.ne' e) (fun e ↦ (interior _ h).2.ne e))

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} {h : HandleSlide P Q}

/-- In the slab placement of the complete colored models, the band surgery
has a common exterior at the level of the cores. Its two isotopies fix every
untouched annulus and the colored graph. -/
theorem FramedPosition.exists_common_core_exterior (S : h.FramedPosition) :
    ∃ A B : AmbientIsotopy,
      let f (x : Space) := S.placement.forward (1,x)
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.graph.surface.support,
        A.forward (t,x) = x ∧ B.forward (t,x) = x) ∧
      (∀ i, i ≠ h.moving → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (S.before i).support,
        A.forward (t,f x) = f x ∧ B.forward (t,f x) = f x) ∧
      ∀ x ∉ (f ∘ h.pants.chart) '' (pantsDomain ∩ Metric.ball 0 (1/2)),
        (x ∈ range (A.endpoint ∘ f ∘ P.link.curve h.moving) ∪
          range (A.endpoint ∘ f ∘ h.parallel.curve 1) ↔
         x ∈ range (B.endpoint ∘ f ∘ Q.link.curve (h.components h.moving))) := by
  let f := S.placement.endMap
  have inj := S.placement.invert.injective
  let T : EmbeddedPants := {
    chart := f ∘ h.pants.chart
    smooth := (S.placement.smooth_atTime 1).comp h.pants.smooth
    regular := fun z hz ↦ by
      rw [fderiv_comp z ((S.placement.smooth_atTime 1).differentiable (by simp) _) (h.pants.smooth.differentiable (by simp) _)]
      exact (S.placement.deriv_bij _).injective.comp (h.pants.regular _ hz)
    embedded := inj.injOn.comp h.pants.embedded (mapsTo_univ ..) }
  let fixedSet := P.graph.surface.support ∪ ⋃ i : {k : Fin m // k ≠ h.moving}, f '' (S.before i).support
  let U := {x : Space | x.2.2 ∈ Ioo (0 : ℝ) 1} ∩ fixedSetᶜ
  have openU : IsOpen U := (isOpen_Ioo.preimage continuous_snd.snd).inter
    (P.graph.surface.isCompact.union (isCompact_iUnion (fun i : {k : Fin m // k ≠ h.moving} ↦
      (S.before i).isCompact_support.image (S.placement.smooth_atTime 1).continuous))).isClosed.isOpen_compl
  have sub : T.chart '' pantsDomain ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    have hp : h.pants.chart z ∈ h.pants.chart '' pantsDomain := ⟨z,hz,rfl⟩
    have hs : h.pants.chart z ∈ h.support := .inl hp
    refine ⟨S.in_slab _ (.inl (.inl hs)),?_⟩
    rintro (old | spectators)
    · have e := inj (S.fixes_graph 1 _ old)
      exact disjoint_left.mp S.disjoint_graph (S.support_subset hs) (e ▸ old)
    · obtain ⟨i,y,hy,eq⟩ := mem_iUnion.mp spectators
      have yy : y = h.pants.chart z := inj eq
      by_cases stat : i.val = h.stationary
      · rw [stat,yy] at hy
        exact disjoint_left.mp S.pants_stationary hp hy
      · exact disjoint_left.mp (S.spectators i i.property stat) (S.support_subset hs) (yy ▸ hy)
  obtain ⟨J,K,fix,core⟩ := T.exists_common_boundary_exterior openU sub
  let A := supportedAmbient J (U := U) (fun _ hx ↦ hx.1) (fun t ht x hx ↦ (fix t ht x hx).1)
  let B := supportedAmbient K (U := U) (fun _ hx ↦ hx.1) (fun t ht x hx ↦ (fix t ht x hx).2)
  refine ⟨A,B,fun t ht x hx ↦ fix t ht x (fun h ↦ h.2 (.inl hx)),?_,?_⟩
  · intro i hi t ht x hx
    exact fix t ht _ (fun h ↦ h.2 (.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,x,hx,rfl⟩)))
  · intro x outside
    have eq := core x outside
    have old (t : ℝ) : J.forward (1,T.chart (circleMap (-1) (1/4) t)) = A.endpoint (f (P.link.curve h.moving t)) :=
      congrArg (A.endpoint ∘ f) (h.bottom_moving t)
    have new (t : ℝ) : K.forward (1,T.chart (circleMap 0 3 t)) = B.endpoint (f (Q.link.curve (h.components h.moving) t)) :=
      congrArg (B.endpoint ∘ f) (h.top t)
    have parallel : range (fun t ↦ J.forward (1,T.chart (circleMap 1 (1/4) t))) =
        range (A.endpoint ∘ f ∘ h.parallel.curve 1) := by
      have e (t : ℝ) := congrArg (A.endpoint ∘ f) (h.bottom_parallel t)
      cases hd : h.sameDirection
      · simp only [hd,Bool.false_eq_true,↓reduceIte] at e
        refine Subset.antisymm (fun _ ⟨t,ht⟩ ↦ ⟨-t,(e t).symm.trans ht⟩) ?_
        rintro _ ⟨t,rfl⟩
        refine ⟨-t,?_⟩
        change (A.endpoint ∘ f) (h.pants.chart (circleMap 1 (1/4) (-t))) = (A.endpoint ∘ f) (h.parallel.curve 1 t)
        simpa only [neg_neg] using e (-t)
      · simp only [hd,↓reduceIte] at e
        exact congrArg range (funext e)
    dsimp only at eq
    rw [funext old,funext new,parallel] at eq
    exact eq

end Turaev94.KirbyCalculus.HandleSlide
