/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CoreSlicing
import Turaev94.RibbonGraphs.Completeness.RegularReading
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Reading a fixed material core after changing the ribbon charts

At two sliced endpoints, fixing all space cores preserves the crossing
depth order, all extremal height germs and every horizontal cut rank.
The framing can vary during the ambient isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter
open scoped Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Changing the widths or framing by an ambient motion with the same terminal
space cores and coupon frames leaves the whole sliced word unchanged. -/
theorem SlicedProjection.readWord_eq_of_fixed_cores {D : StandardProjection G} (d : D.SlicedProjection)
    (I : AmbientIsotopy) (hi : I.FixesCollars) {E : StandardProjection (G.moved I hi)}
    (e : E.SlicedProjection) (frames : E.frame = D.frame)
    (fixed : ∀ i u, G.surface.AdmissibleParameter i u →
      (G.moved I hi).surface.coreCurve i u = G.surface.coreCurve i u) :
    d.readWord = e.readWord := by
  let H := G.moved I hi
  let M := H.surface
  let m := G.surface.movedCorePoints I hi
  have idx (p : G.surface.CorePoint) : (m p).1 = p.1 := by obtain ⟨_ | _,_⟩ := p <;> rfl
  have arg (p : G.surface.CorePoint) : (m p).2.val = p.2.val := by obtain ⟨_ | _,_⟩ := p <;> rfl
  have onArc (i : G.surface.Strand) : EqOn (M.projectedCore i) (G.surface.projectedCore i) (Icc 0 1) :=
    fun u hu ↦ congrArg picture (fixed i u (G.surface.admissibleParameter_of_mem_Icc i hu))
  have loc (p : G.surface.CorePoint) : M.location (m p) = G.surface.location p := by
    unfold RibbonSurface.location
    rw [arg,idx]
    exact onArc p.1 (G.surface.coreParam_mem_Icc p)
  have tan (p : G.surface.CorePoint) : M.tangent (m p) = G.surface.tangent p := by
    unfold RibbonSurface.tangent
    rw [arg,idx]
    have mem := G.surface.coreParam_mem_Icc p
    have ud := uniqueDiffOn_Icc_zero_one p.2.val mem
    exact (((M.contDiff_projectedCore p.1).differentiable (by decide) _).derivWithin ud).symm.trans
      ((derivWithin_congr (onArc p.1) (onArc p.1 mem)).trans
        (((G.surface.contDiff_projectedCore p.1).differentiable (by decide) _).derivWithin ud))
  have depth (p : G.surface.CorePoint) : M.depthCoord (m p) = G.surface.depthCoord p := by
    unfold RibbonSurface.depthCoord
    rw [arg,idx]
    exact congrArg (fun x : Space ↦ x.2.1) (fixed _ _ (G.surface.admissibleParameter_of_mem_Icc _ (G.surface.coreParam_mem_Icc p)))
  have over (p q : G.surface.CorePoint) : M.Overcrossing (m p) (m q) ↔ G.surface.Overcrossing p q := by
    simp only [RibbonSurface.Overcrossing,loc,depth]
  have interior (p : G.surface.CorePoint) : M.InteriorParameter (m p) ↔ G.surface.InteriorParameter p := by
    obtain ⟨b | j,u⟩ := p <;> rfl
  have height (p : G.surface.CorePoint) (hp : G.surface.InteriorParameter p) :
      M.heightFunction p.1 =ᶠ[𝓝 p.2.val] G.surface.heightFunction p.1 := by
    suffices h : ∀ᶠ u in 𝓝 p.2.val, G.surface.AdmissibleParameter p.1 u from
      h.mono fun u hu ↦ congrArg (fun x : Space ↦ x.2.2) (fixed p.1 u hu)
    obtain ⟨b | j,u⟩ := p
    · exact Icc_mem_nhds hp.1 hp.2
    · exact Eventually.of_forall fun _ ↦ trivial
  have occurs (e : Event G) : (Event.moveEquiv I hi e).Occurs ↔ e.Occurs := by
    cases e with
    | coupon => rfl
    | crossing p q =>
      obtain ⟨_ | _,_⟩ := p <;> obtain ⟨_ | _,_⟩ := q <;> exact over _ _
    | minimum p =>
      change M.InteriorParameter (m p) ∧ IsLocalMin (M.heightFunction (m p).1) (m p).2.val ↔ _
      rw [arg,idx,interior]
      exact ⟨fun h ↦ ⟨h.1,h.2.congr (height p h.1)⟩,fun h ↦ ⟨h.1,h.2.congr (height p h.1).symm⟩⟩
    | maximum p =>
      change M.InteriorParameter (m p) ∧ IsLocalMax (M.heightFunction (m p).1) (m p).2.val ↔ _
      rw [arg,idx,interior]
      exact ⟨fun h ↦ ⟨h.1,h.2.congr (height p h.1)⟩,fun h ↦ ⟨h.1,h.2.congr (height p h.1).symm⟩⟩
  have read (f : LocalFeature H) : ∃ g : LocalFeature G, Event.moveEquiv I hi g.event = f.event ∧ g.read = f.read := by
    have dir (p : G.surface.CorePoint) : M.direction (m p).1 = G.surface.direction p.1 := by
      obtain ⟨_ | _,_⟩ := p <;> rfl
    have color (p : G.surface.CorePoint) : strandColor H (m p).1 = strandColor G p.1 := by
      obtain ⟨_ | _,_⟩ := p <;> rfl
    have rc (p : G.surface.CorePoint) (a b) : regularColor H (m p) a = regularColor G p b := by
      unfold regularColor
      erw [dir p,tan p,color p]
    cases f with
    | coupon q => exact ⟨.coupon q,rfl,rfl⟩
    | crossing p q ho hp hq =>
      obtain ⟨p,rfl⟩ := m.surjective p
      obtain ⟨q,rfl⟩ := m.surjective q
      refine ⟨.crossing p q ((over p q).mp ho) (tan p ▸ hp) (tan q ▸ hq),rfl,?_⟩
      simp only [LocalFeature.read]
      have slopes : (G.surface.tangent q).1 / (G.surface.tangent q).2 <
          (G.surface.tangent p).1 / (G.surface.tangent p).2 ↔
          (M.tangent (m q)).1 / (M.tangent (m q)).2 < (M.tangent (m p)).1 / (M.tangent (m p)).2 := by
        rw [tan p,tan q]
      erw [rc p hp (tan p ▸ hp),rc q hq (tan q ▸ hq)]
      exact if_congr slopes rfl rfl
    | minimum p h =>
      obtain ⟨p,rfl⟩ := m.surjective p
      refine ⟨.minimum p ((occurs (.minimum p)).mp h),rfl,?_⟩
      simp only [LocalFeature.read]
      erw [dir p,tan p,color p]
    | maximum p h =>
      obtain ⟨p,rfl⟩ := m.surjective p
      refine ⟨.maximum p ((occurs (.maximum p)).mp h),rfl,?_⟩
      simp only [LocalFeature.read]
      erw [dir p,tan p,color p]
  let v := Event.moveEquiv (G := G) I hi
  have coords (a : Event G) :
      (v a).lower E = a.lower D ∧ (v a).upper E = a.upper D ∧ (v a).left E = a.left D := by
    cases a with
    | coupon q => exact ⟨congrArg CouponFrame.bottom (congrFun frames q),
        congrArg CouponFrame.top (congrFun frames q),congrArg CouponFrame.left (congrFun frames q)⟩
    | crossing p _ | minimum p | maximum p =>
      exact ⟨congrArg Prod.snd (loc p),congrArg Prod.snd (loc p),congrArg Prod.fst (loc p)⟩
  let bij := v.subtypeEquiv (fun a ↦ (occurs a).symm)
  apply d.readWord_eq_of_event_continuation e bij
  · intro a b h
    change (v a.val).lower E < (v b.val).lower E
    rwa [(coords _).1,(coords _).1]
  · intro A B hit
    change v A.feature.event = B.feature.event at hit
    obtain ⟨f,ev,letter⟩ := read B.feature
    have same := LocalFeature.event_injective (v.injective (ev.trans hit.symm))
    refine ⟨same ▸ letter,?_⟩
    rw [← hit,(coords _).1,(coords _).2.1,(coords _).2.2]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg Set.ncard
    ext u
    have dom : M.coreDomain i = G.surface.coreDomain i := by cases i <;> rfl
    simp only [mem_ofPred_eq]
    erw [dom]
    exact and_congr_right fun hu ↦ by
      rw [onArc i (G.surface.coreParam_mem_Icc (⟨i,u,hu⟩ : G.surface.CorePoint))]

end Turaev94.RibbonGraphs.StandardProjection
