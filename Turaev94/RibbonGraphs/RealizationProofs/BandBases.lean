/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Isotopy
import Turaev94.RibbonGraphs.JuxtaposedPieces

/-!
# Identifying the starting base of a band in two presentations

The base at a free port is prescribed by the boundary. At a coupon it is the interval at
the corresponding position in the attachment list. The signed color at each port determines
whether this base is the starting end. These data recover the directed bases of an open
component of a geometric stack without comparing the parametrizations chosen for it.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)}

private abbrev PortOf (G : ColoredRibbonSurface C s t) :=
  Port s.length t.length G.surface.coupons G.surface.arity

private abbrev portSet (G : ColoredRibbonSurface C s t) (p : PortOf G) :=
  LateralPlacement.portBase G.surface.toRibbonPieces G.surface.arity G.surface.interval p

private def Port.positiveAway {k l c a} : Port k l c a → Bool
  | .input _ | .coupon _ .top _ => false
  | .output _ | .coupon _ .bottom _ => true

private def colorIsDown {C : Type*} : SignedColor C → Bool
  | .down _ => true
  | .up _ => false

private theorem away_iff (G : ColoredRibbonSurface C s t) (p : PortOf G) :
    (G.surface.band (G.surface.ends.symm p).1).start = (G.surface.ends.symm p).2 ↔
      colorIsDown (G.surface.signedColor G.bandColor p) = p.positiveAway := by
  by_cases h : (G.surface.band (G.surface.ends.symm p).1).start = (G.surface.ends.symm p).2
  all_goals
    cases p with
    | input i | output i => simp [RibbonSurface.signedColor,Port.positiveAway,colorIsDown,h]
    | coupon q e i => cases e <;> simp [RibbonSurface.signedColor,Port.positiveAway,colorIsDown,h]

private theorem inv_base_eq (G : ColoredRibbonSurface C s t) (p : PortOf G) :
    (G.surface.band (G.surface.ends.symm p).1).base (G.surface.ends.symm p).2 = portSet G p := by
  rw [G.surface.base_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  cases p <;> rfl

variable {G H : ColoredRibbonSurface C s t}
  (c : Fin G.surface.coupons → Fin H.surface.coupons)
  (ha : ∀ q e, G.surface.attachmentImages q e = H.surface.attachmentImages (c q) e)
  (hc : ∀ q e, G.surface.couponBoundary G.bandColor q e = H.surface.couponBoundary H.bandColor (c q) e)

include c ha hc in
private theorem corresponding_port (p : PortOf G) : ∃ p' : PortOf H,
    portSet G p = portSet H p' ∧ G.surface.signedColor G.bandColor p = H.surface.signedColor H.bandColor p' ∧
    p.positiveAway = p'.positiveAway := by
  cases p with
  | input i => exact ⟨.input i,rfl,(G.input_colors i).trans (H.input_colors i).symm,rfl⟩
  | output i => exact ⟨.output i,rfl,(G.output_colors i).trans (H.output_colors i).symm,rfl⟩
  | coupon q e i =>
    have n := congrArg List.length (ha q e)
    simp only [RibbonSurface.attachmentImages,List.length_ofFn] at n
    let j : Fin (H.surface.arity (c q) e) := ⟨i.val, n ▸ i.isLt⟩
    have hi : i.val < (G.surface.attachmentImages q e).length := by simp [RibbonSurface.attachmentImages]
    have hj : i.val < (G.surface.couponBoundary G.bandColor q e).length := by simp [RibbonSurface.couponBoundary]
    refine ⟨.coupon (c q) e j, ?_, ?_, by cases e <;> rfl⟩
    · have h := List.getElem_of_eq (ha q e) hi
      simpa only [portSet,LateralPlacement.portBase,j,RibbonSurface.attachmentImages,List.getElem_ofFn] using h
    · have h := List.getElem_of_eq (hc q e) hj
      simpa only [j,RibbonSurface.couponBoundary,List.getElem_ofFn] using h

include c ha hc in
private theorem matching_base {b : Fin G.surface.bands} {d : Fin H.surface.bands}
    (hs : ∀ e, (G.surface.band b).base e ⊆ (H.surface.band d).support) (e : Base) :
    ∃ f : Base, (G.surface.band b).base e = (H.surface.band d).base f ∧
      ((G.surface.band b).start = e ↔ (H.surface.band d).start = f) := by
  let p := G.surface.ends (b,e)
  have hp : G.surface.ends.symm p = (b,e) := G.surface.ends.symm_apply_apply _
  obtain ⟨p',hset,hsg,hpol⟩ := corresponding_port c ha hc p
  have hbase := ((inv_base_eq G p).trans hset).trans (inv_base_eq H p').symm
  simp only [hp] at hbase
  have he : (G.surface.band b).param (0,e.coordinate) ∈ (G.surface.band b).base e :=
    ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
  have hi : (H.surface.ends.symm p').1 = d := by
    by_contra hn
    exact Set.disjoint_left.mp (H.surface.disjoint_bands hn)
      ((H.surface.band _).base_subset_support _ (hbase ▸ he))
      (hs e he)
  have hdir := (away_iff G p).trans ((by rw [hsg,hpol] : _ ↔ _).trans (away_iff H p').symm)
  simp only [hp,hi] at hdir hbase
  exact ⟨_,hbase,hdir⟩

include c ha hc in
/-- Corresponding band supports in presentations with the same boundary and coupon slots
have the same directed bases up to a bijection of the two parameter endpoints. -/
theorem band_bases_of_base_subset {b : Fin G.surface.bands} {d : Fin H.surface.bands}
    (hs : ∀ e, (G.surface.band b).base e ⊆ (H.surface.band d).support) :
    ∃ E : Base ≃ Base, E (G.surface.band b).start = (H.surface.band d).start ∧
      ∀ e, (G.surface.band b).base e = (H.surface.band d).base (E e) := by
  classical
  obtain ⟨f, hf₀, hf₁⟩ := matching_base c ha hc hs .bottom
  obtain ⟨g, hg₀, hg₁⟩ := matching_base c ha hc hs .top
  cases hj : (G.surface.band b).start <;> cases hk : (H.surface.band d).start <;>
    cases f <;> cases g <;> simp_all
  all_goals first
    | exact ⟨Equiv.refl _,rfl,fun e ↦ by cases e <;> assumption⟩
    | exact ⟨Equiv.swap .bottom .top,by decide,fun e ↦ by cases e <;> simp_all⟩

/-- The underlying support of a band is the first projection of its oriented support. -/
theorem RibbonSurface.band_support_eq_image (G : RibbonSurface k l) (i : Fin G.bands) :
    (G.band i).support = Prod.fst '' (G.band i).orientedSupport := by
  obtain ⟨v,_,hv,_,_,_⟩ := G.orientation
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨((G.band i).param p,v _),⟨p,hp,rfl,hv i p hp⟩,rfl⟩
  · rintro ⟨⟨x,w⟩,⟨p,hp,rfl,_⟩,rfl⟩
    exact ⟨p,hp,rfl⟩

end Turaev94.RibbonGraphs
