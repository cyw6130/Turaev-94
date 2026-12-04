/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.CouponScalars
import Turaev94.RibbonGraphs.ProjectionProofs.EventSlices
import Turaev94.RibbonGraphs.ProjectionProofs.CouponFree

/-!
# Isotopy completeness for diagrams consisting entirely of coupons

An arbitrary ambient isotopy between two such diagrams gives a bijection of
their coupons preserving morphism labels. Completeness of the two slicings
shows that the words use precisely these matched labels, once each. Exchanging
their heights is allowed by monoidal interchange.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory RibbonWord

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t}
variable {D : StandardProjection G} {E : StandardProjection H}

private theorem couponScalar_congr {I : AmbientIsotopy} (m : ColoredMatching I G H)
    {hb : G.surface.bands = 0} {hb' : H.surface.bands = 0} (q : Fin G.surface.coupons) :
    couponScalar hb q = couponScalar hb' (m.coupons q) := by
  have eq_scalar {a b a' b' : List (SignedColor C)}
      (f : boundaryObject a ⟶ boundaryObject b) (g : boundaryObject a' ⟶ boundaryObject b')
      (ha : a = []) (hb : b = []) (ha' : a' = []) (hb' : b' = []) (he : HEq f g) :
      ((ofGenerator (.coupon f)).castBoundary ha hb : RibbonWord (C := C) [] []) =
        (ofGenerator (.coupon g)).castBoundary ha' hb' := by
    subst a b a' b'
    rw [eq_of_heq he]
  exact eq_scalar _ _ _ _ _ _ (m.coupon_color q)

private theorem coupon_indices_nodup (d : D.SlicedProjection)
    (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0) :
    (d.slices.events.map (Event.couponIndex hb ha)).Nodup := by
  apply List.Nodup.map
  · intro a b h
    exact (a.coupon_couponIndex hb ha).symm.trans
      ((congrArg Event.coupon h).trans (b.coupon_couponIndex hb ha))
  · apply d.ordered.imp
    intro a b h eq
    subst b
    exact (a.lower_le_upper D).not_gt h

private theorem mem_coupon_indices (d : D.SlicedProjection)
    (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0) (q : Fin G.surface.coupons) :
    q ∈ d.slices.events.map (Event.couponIndex hb ha) :=
  List.mem_map.mpr ⟨.coupon q, (d.complete (.coupon q)).mpr trivial, rfl⟩

/-- Realization equality gives a permutation of the scalar events, including
multiplicities when several coupons carry the same morphism. -/
private theorem coupon_letters_perm {I : AmbientIsotopy} (m : ColoredMatching I G H)
    (d : D.SlicedProjection) (e : E.SlicedProjection)
    (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0)
    (hb' : H.surface.bands = 0) (ha' : H.surface.annuli = 0) :
    (d.slices.events.map (fun x ↦ couponScalar hb (x.couponIndex hb ha))).Perm
      (e.slices.events.map (fun x ↦ couponScalar hb' (x.couponIndex hb' ha'))) := by
  let l := d.slices.events.map (Event.couponIndex hb ha)
  let r := e.slices.events.map (Event.couponIndex hb' ha')
  have hp : (l.map m.coupons).Perm r := by
    apply (List.perm_ext_iff_of_nodup ((coupon_indices_nodup d hb ha).map m.coupons.injective)
      (coupon_indices_nodup e hb' ha')).mpr
    intro q
    obtain ⟨p, rfl⟩ := m.coupons.surjective q
    exact iff_of_true (List.mem_map.mpr ⟨p, mem_coupon_indices d hb ha p, rfl⟩)
      (mem_coupon_indices e hb' ha' _)
  have labels := hp.map (couponScalar hb')
  simpa only [l, r, List.map_map, Function.comp_def, ← couponScalar_congr (hb := hb) m]
    using labels

/-- Completeness for an arbitrary isotopy from a colored surface consisting
entirely of coupons. The other endpoint may be any sliced representative. -/
theorem wordEquiv_of_realization_eq_of_no_strands (d : D.SlicedProjection)
    (e : E.SlicedProjection) (h : d.realization = e.realization)
    (hb : G.surface.bands = 0) (ha : G.surface.annuli = 0) :
    WordEquiv true d.readWord e.readWord := by
  obtain ⟨rfl, rfl⟩ := boundaries_eq_nil_of_bands_eq_zero hb
  obtain ⟨I, ⟨m⟩⟩ := (G.isotopyClass_eq_iff H).mp h
  have hb' := (Fin.equiv_iff_eq.mp ⟨m.bands⟩).symm.trans hb
  have ha' := (Fin.equiv_iff_eq.mp ⟨m.annuli⟩).symm.trans ha
  obtain ⟨_, hd⟩ := d.slices.wordEquiv_scalarProduct hb ha rfl
  obtain ⟨_, he⟩ := e.slices.wordEquiv_scalarProduct hb' ha' rfl
  exact hd.trans ((scalarProduct_perm (coupon_letters_perm m d e hb ha hb' ha') true).trans he.symm)

/-- Restrict the coupon-only completeness case to a representative of the empty tangle. -/
theorem wordEquiv_false_of_realization_eq_of_no_strands {K : ColoredRibbonTangle C s t}
    {P : StandardProjection K.val} (d : P.SlicedProjection) (e : E.SlicedProjection)
    (h : d.realization = e.realization) (hb : K.val.surface.bands = 0)
    (ha : K.val.surface.annuli = 0) : WordEquiv false d.readWord e.readWord :=
  (wordEquiv_of_realization_eq_of_no_strands d e h hb ha).false_of_couponFree d.couponFree_readWord

end Turaev94.RibbonGraphs.StandardProjection
