/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistEvents
public import Turaev94.RibbonGraphs.Soundness.BundleTwistReading
public import Turaev94.RibbonGraphs.Soundness.BundleTwistTensor
public import Turaev94.RibbonGraphs.Soundness.WordSoundness

/-!
# The balancing recursion for a rigid bundle turn

The orbital braid has the word `crossRight ≫ crossLeft`. Together with the
juxtaposed spins on the two disks this identifies the recursive step for
arbitrary ordered signed boundaries.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set CategoryTheory StandardProjection RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (i : CrossingSign) (a : SignedColor C) (s : List (SignedColor C))

def passage (b : Bool) := List.ofFn (fun j : Fin s.length ↦ (crossingFeature i a s b j).event)

private theorem passage_mem (b : Bool) (e : Event (orbitalSurface i a s)) :
    e ∈ passage i a s b ↔ ∃ j, e = (crossingFeature i a s b j).event := by
  simp [passage,List.mem_ofFn,eq_comm]

private theorem forward_order :
    (passage i a s true).Pairwise fun e g ↦ e.upper (projection i a s) < g.lower (projection i a s) := by
  rw [passage,List.ofFn_eq_map,List.pairwise_map]
  exact (List.pairwise_lt_finRange _).imp fun {j k} h ↦ ((feature_position i a s true j).2.1).trans_lt
    ((crossingLevel_outward_mono _ h).trans_eq (feature_position i a s true k).1.symm)

private theorem backward_order :
    (passage i a s false).reverse.Pairwise fun e g ↦ e.upper (projection i a s) < g.lower (projection i a s) := by
  rw [List.pairwise_reverse,passage,List.ofFn_eq_map,List.pairwise_map]
  exact (List.pairwise_lt_finRange _).imp fun {j k} h ↦ ((feature_position i a s false k).2.1).trans_lt
    ((crossingLevel_return_anti _ h).trans_eq (feature_position i a s false j).1.symm)

theorem exists_orbit_slicing :
    ∃ d : (projection i a s).SlicedProjection, WordEquiv false d.readWord
      ((crossRight i a s).comp (crossLeft i a s)) := by
  let c (j : Fin s.length) := s[j]
  let ev (b : Bool) (j : Fin s.length) := (crossingFeature i a s b j).event
  let slots := List.finRange s.length
  have outward := CouponSlide.exists_crossing_block (D := projection i a s) a i c (ev true) slots (by
    intro L j R split
    obtain ⟨S,hs,hl,hr⟩ := exists_orbital_slice i a s true j L R split
    exact ⟨S,congrArg LocalFeature.event hs,hl,hr,(congrArg LocalFeature.read hs).trans (feature_read ..)⟩)
  have back := exists_return_block (D := projection i a s) a i c (ev false) slots (by
    intro L j R split
    obtain ⟨S,hs,hl,hr⟩ := exists_orbital_slice i a s false j L R split
    exact ⟨S,congrArg LocalFeature.event hs,hl,hr,(congrArg LocalFeature.read hs).trans (feature_read ..)⟩)
  have colors : slots.map c = s := List.ofFn_eq_map.symm.trans List.ofFn_getElem
  have assembled (w : List (SignedColor C)) (h : slots.map c = w) :
      ∃ d : Slices (projection i a s) (a::w) (a::w), d.events = passage i a s true ++ (passage i a s false).reverse ∧
        WordEquiv false d.readWord ((crossRight i a w).comp (crossLeft i a w)) := by
    subst w
    obtain ⟨l,hl,wl⟩ := outward
    obtain ⟨r,hr,wr⟩ := back
    exact ⟨l.append r,(Slices.events_append ..).trans (congrArg₂ List.append (hl.trans List.ofFn_eq_map.symm)
      (hr.trans (congrArg List.reverse List.ofFn_eq_map.symm))),(l.append_readWord r).trans (.comp wl wr)⟩
  obtain ⟨d,he,hw⟩ := assembled s colors
  refine ⟨⟨generic ..,d,?_,?_⟩,hw⟩
  · intro e
    rw [he,List.mem_append,List.mem_reverse,passage_mem,passage_mem,occurrence]
    constructor
    · rintro (⟨j,hj⟩|⟨j,hj⟩)
      exacts [⟨true,j,hj⟩,⟨false,j,hj⟩]
    · rintro ⟨b,j,hj⟩
      cases b
      exacts [.inr ⟨j,hj⟩,.inl ⟨j,hj⟩]
  · rw [he,List.pairwise_append]
    refine ⟨forward_order ..,backward_order ..,?_⟩
    intro x hx y hy
    obtain ⟨j,rfl⟩ := (passage_mem ..).mp hx
    obtain ⟨k,rfl⟩ := (passage_mem ..).mp (List.mem_reverse.mp hy)
    rw [(feature_position i a s true j).2.1,(feature_position i a s false k).1]
    exact ((crossingLevel_spec _ true j).1.2).trans (crossingLevel_spec _ false k).1.1

variable (M : RibbonGraphCategoryData C)
variable (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
    cast (M.same s t).symm d.realization = M.evalInGeom d.readWord)

include h

theorem orbit_model : GeometricModel ((crossRight i a s).comp (crossLeft i a s)) (orbitalSurface i a s) := by
  obtain ⟨d,hw⟩ := exists_orbit_slicing i a s
  apply (geometricModel_iff_evalInGeom_eq M).mpr
  exact (evalInGeom_eq_of_tangle_equiv_of_moveReconstructions M (.of_reconstruction M h) hw).symm.trans (h d).symm

/-- A turn about two disjoint disks is their two local spins followed by a double block crossing. -/
theorem bundle_cons_model {u : RibbonWord [a] [a]} {v : RibbonWord s s}
    (hu : GeometricModel u (CouponBelt.bundle (turns i) [a]).val)
    (hv : GeometricModel v (CouponBelt.bundle (turns i) s).val) :
    GeometricModel ((u.tensor v).comp ((crossRight i a s).comp (crossLeft i a s)))
      (CouponBelt.bundle (turns i) (a::s)).val := by
  apply (geometricModel_iff_evalInGeom_eq M).mpr
  exact (congrArg₂ (@CategoryStruct.comp (RibbonGraphCat C) M.category.toCategoryStruct _ _ _)
    ((localSpins_model hu hv).evalInGeom_eq M) ((orbit_model i a s M h).evalInGeom_eq M)).trans
    (bundleArrow_eq_localSpins_comp_orbit (turns i) a s M).symm

end Turaev94.RibbonGraphs.BundleTwist
