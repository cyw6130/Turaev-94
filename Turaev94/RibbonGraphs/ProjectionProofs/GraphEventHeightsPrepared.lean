/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeights
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsMorse
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsMap
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsTransport
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsIsotopy

/-!
# Reserving coupon intervals in Morse projections

Compress each rectangular frame into a separate interval avoiding all marked
heights. Increasing height germs along the cores preserve the critical set,
and the unchanged germs at marked locations preserve second derivatives.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Filter Function
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- A Morse projection with height-regular double points can be made generic
by first compressing coupons, then separating its point events. -/
theorem exists_isGeneric_of_regular_morse (D : StandardProjection G)
    (morse : ∀ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 →
      G.surface.InteriorParameter p ∧ deriv (deriv (G.surface.heightFunction p.1)) p.2.val ≠ 0)
    (reg : ∀ p q, G.surface.Overcrossing p q →
      (G.surface.tangent p).2 ≠ 0 ∧ (G.surface.tangent q).2 ≠ 0) :
    ∃ (H : ColoredRibbonSurface C s t) (E : StandardProjection H),
      H.isotopyClass = G.isotopyClass ∧ E.IsGeneric := by
  let P := G.surface
  obtain ⟨finite,crit,_,_⟩ := finite_and_extrema_of_morse_cores G morse
  let B := (P.location '' {p : P.CorePoint | (P.tangent p).2 = 0}) ∪
    ((fun pq : P.CorePoint × P.CorePoint ↦ P.location pq.1) '' {pq | P.Overcrossing pq.1 pq.2})
  have marked : B.Finite := D.finite_point_locations finite
  have markCrit (p : P.CorePoint) (hz : (P.tangent p).2 = 0) : P.location p ∈ B := Or.inl ⟨p,hz,rfl⟩
  have markCross (p q : P.CorePoint) (hc : P.Overcrossing p q) : P.location p ∈ B := Or.inr ⟨(p,q),hc,rfl⟩
  have off (q) : Disjoint (D.frame q).rectangle B := by
    apply disjoint_left.mpr
    rintro _ hr (⟨p,hp,rfl⟩ | ⟨⟨p,r⟩,hc,rfl⟩)
    · rcases crit p hp with mn | mx
      · exact Event.pointLocation_off_frame D (e := .minimum p) trivial mn q hr
      · exact Event.pointLocation_off_frame D (e := .maximum p) trivial mx q hr
    · exact Event.pointLocation_off_frame D (e := .crossing p r) trivial hc q hr
  obtain ⟨c,V,targets,disj⟩ := exists_coupon_target_heights D.frame (marked.image Prod.snd)
  obtain ⟨h,g,sm,pos,⟨δ,hδ,col⟩,fg,fixed,germ⟩ := D.exists_coupon_height_map marked off c V
    (fun q ↦ Ioo_subset_Icc_self (targets q).1) (fun q ↦ (targets q).2.1.mem_nhds (targets q).2.2.1)
  obtain ⟨I,fix,endp⟩ := exists_ambientIsotopy_of_increasing_height h sm pos hδ col
  obtain ⟨E,frame,cross⟩ := D.exists_movedVerticalProjection I fix h sm pos endp g
    (fun q ↦ (fg q).2.1) (fun q ↦ (fg q).1) (fun q ↦ (fg q).2.2.2)
  let K := G.moved I fix
  let e := P.movedCorePoints I fix
  have height (r : P.Strand) : K.surface.heightFunction r = uncurry h ∘ P.projectedCore r :=
    funext fun u ↦ congrArg Prod.snd (P.moved_projectedCore_vertical I fix endp r u)
  have dz (p : P.CorePoint) : (K.surface.tangent (e p)).2 = deriv (K.surface.heightFunction p.1) p.2.val := by
    obtain ⟨b | i,u⟩ := p
    · exact (K.surface.deriv_heightFunction (e ⟨.inl b,u⟩)).symm
    · exact (K.surface.deriv_heightFunction (e ⟨.inr i,u⟩)).symm
  have keep (p : P.CorePoint) (hp : P.location p ∈ B) :
      K.surface.heightFunction p.1 =ᶠ[𝓝 p.2.val] P.heightFunction p.1 := by
    rw [height]
    exact (P.contDiff_projectedCore p.1).continuous.continuousAt.eventually (fixed _ hp)
  have zero (p : P.CorePoint) : (K.surface.tangent (e p)).2 = 0 ↔ (P.tangent p).2 = 0 := by
    obtain ⟨k,ks,kp,kg⟩ := germ p
    have eq : K.surface.heightFunction p.1 =ᶠ[𝓝 p.2.val] k ∘ P.heightFunction p.1 := by
      rw [height]
      exact (P.contDiff_projectedCore p.1).continuous.continuousAt.eventually kg
    have dh : DifferentiableAt ℝ (P.heightFunction p.1) p.2.val :=
      (P.contDiff_projectedCore p.1).snd.differentiable (by decide) _
    rw [dz,eq.deriv_eq,deriv_comp _ (ks.differentiable (by decide) _) dh,P.deriv_heightFunction,
      mul_eq_zero,or_iff_right (kp _).ne']
  have newMorse (v : K.surface.CorePoint) (hv : (K.surface.tangent v).2 = 0) :
      K.surface.InteriorParameter v ∧ deriv (deriv (K.surface.heightFunction v.1)) v.2.val ≠ 0 := by
    obtain ⟨p,rfl⟩ := e.surjective v
    have ho := (zero p).mp hv
    have hi := morse p ho
    have eq := (keep p (markCrit p ho)).deriv.deriv_eq
    obtain ⟨b | j,u⟩ := p <;> exact ⟨hi.1,eq ▸ hi.2⟩
  have markedHeight (p : P.CorePoint) (hp : P.location p ∈ B) : (K.surface.location (e p)).2 ∈ Prod.snd '' B := by
    have eq := (keep p hp).self_of_nhds
    refine ⟨P.location p,hp,?_⟩
    obtain ⟨b | j,u⟩ := p <;> exact eq.symm
  have frameRange (q) : Icc (E.frame q).bottom (E.frame q).top ⊆ V q := by
    rw [frame]
    intro z hz
    obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc (D.frame q).height_pos.le (fg q).1.continuousOn hz
    exact (fg q).2.2.1 hv
  have avoids (p : P.CorePoint) (hp : P.location p ∈ B) (q) :
      (K.surface.location (e p)).2 ∉ Icc (E.frame q).bottom (E.frame q).top :=
    fun hit ↦ disjoint_left.mp (targets q).2.2.2 (frameRange q hit) (markedHeight p hp)
  obtain ⟨hf,cr,mn,mx⟩ := finite_and_extrema_of_morse_cores K newMorse
  obtain ⟨H,D',eq,hg⟩ := E.exists_isGeneric_of_morse_off_coupon_intervals
    (fun i j hn ↦ (disj hn).mono (frameRange i) (frameRange j)) (by
      intro v hp hv q
      cases v with
      | crossing p r =>
        obtain ⟨p,rfl⟩ := e.surjective p
        obtain ⟨r,rfl⟩ := e.surjective r
        exact avoids p (markCross p r ((cross p r).mp hv)) q
      | minimum p | maximum p =>
        obtain ⟨p,rfl⟩ := e.surjective p
        have hz := (K.surface.deriv_heightFunction (e p)).symm.trans hv.2.deriv_eq_zero
        exact avoids p (markCrit p ((zero p).mp hz)) q
      | coupon => exact hp.elim) (by
      intro p q hc
      obtain ⟨p,rfl⟩ := e.surjective p
      obtain ⟨q,rfl⟩ := e.surjective q
      have hr := reg p q ((cross p q).mp hc)
      exact ⟨fun h ↦ hr.1 ((zero p).mp h),fun h ↦ hr.2 ((zero q).mp h)⟩) hf cr mn mx
  exact ⟨H,D',eq.trans (G.moved_isotopyClass I fix),hg⟩

end Turaev94.RibbonGraphs.StandardProjection
