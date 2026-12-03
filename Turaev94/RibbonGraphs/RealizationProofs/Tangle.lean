/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CouponFree
public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.Juxtaposition

/-!
# Restricting geometric realization to ribbon tangles

Coupon count is an invariant of colored ambient isotopy and is additive on representatives
of a stack or juxtaposition. This identifies the realization predicate and both geometric
existentials of the tangle presentation with their graph counterparts.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v : List (SignedColor C)}

theorem AmbientIsotopic.coupons_eq {G H : ColoredRibbonSurface C s t} (h : AmbientIsotopic G H) :
    G.surface.coupons = H.surface.coupons := by
  obtain ⟨_, ⟨m⟩⟩ := h
  exact Fin.equiv_iff_eq.mp ⟨m.coupons⟩

theorem StackedRepresentative.coupons_eq {G : ColoredRibbonSurface C s t}
    {H : ColoredRibbonSurface C t u} {K : ColoredRibbonSurface C s u}
    (S : StackedRepresentative G H K) : K.surface.coupons = G.surface.coupons + H.surface.coupons :=
  Fin.equiv_iff_eq.mp ⟨S.coupons.symm.trans finSumFinEquiv⟩

theorem Juxtaposition.coupons_eq {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {K : ColoredRibbonSurface C (s ++ u) (t ++ v)} (J : Juxtaposition G H K) :
    K.surface.coupons = G.surface.coupons + H.surface.coupons :=
  Fin.equiv_iff_eq.mp ⟨J.coupons.symm.trans finSumFinEquiv⟩

/-- Sliced realization in the coupon-free presentation of Turaev I.3.3. -/
def _root_.Turaev94.RibbonWord.RealizesTangle (w : RibbonWord s t) (g : RibbonTangleHom C s t) :
    Prop :=
  ∃ (K : ColoredRibbonTangle C s t) (D : StandardProjection K.val) (d : SlicedProjection D),
    d.realization = g.toRibbonGraphHom ∧ WordEquiv false d.readWord w

/-- The two realization predicates agree on every class in the tangle subcategory. -/
theorem _root_.Turaev94.RibbonWord.realizesTangle_iff (w : RibbonWord s t)
    (g : RibbonTangleHom C s t) : w.RealizesTangle g ↔ w.Realizes g.toRibbonGraphHom := by
  induction g using Quotient.inductionOn with | _ G =>
    constructor
    · rintro ⟨K, D, d, h, hw⟩
      exact ⟨K.val, D, d, h, hw.allow_coupons⟩
    · rintro ⟨K, D, d, h, hw⟩
      have iso := (K.isotopyClass_eq_iff G.val).mp h
      have hc := iso.coupons_eq.trans G.property
      exact ⟨⟨K, hc⟩, D, d, h, hw.of_couponFree (d.couponFree_iff.mpr hc)⟩

/-- Any graph realization of a coupon-free word lifts to a tangle class. -/
theorem _root_.Turaev94.RibbonWord.Realizes.exists_tangle {w : RibbonWord s t}
    {g : RibbonGraphHom C s t} (h : w.Realizes g) (hw : w.CouponFree) :
    ∃ k : RibbonTangleHom C s t, k.toRibbonGraphHom = g ∧ w.RealizesTangle k := by
  obtain ⟨H, D, d, rfl, he⟩ := h
  have free := he.couponFree_iff.mpr hw
  let K : ColoredRibbonTangle C s t := ⟨H, d.couponFree_iff.mp free⟩
  exact ⟨Quotient.mk _ K, rfl, K, D, d, rfl, he.of_couponFree free⟩

/-- Equality in the tangle quotient is the same as equality of the two sliced realizations. -/
theorem SlicedProjection.tangle_eq_iff {G H : ColoredRibbonTangle C s t}
    {D : StandardProjection G.val} {E : StandardProjection H.val}
    (d : SlicedProjection D) (e : SlicedProjection E) :
    (Quotient.mk _ G : RibbonTangleHom C s t) = Quotient.mk _ H ↔ d.realization = e.realization :=
  ⟨congrArg RibbonTangleHom.toRibbonGraphHom, fun he ↦ RibbonTangleHom.toRibbonGraphHom_injective he⟩

/-- The graph and tangle formulations of unique realization agree for a tangle word. -/
theorem _root_.Turaev94.RibbonWord.existsUnique_realizesTangle_iff (w : RibbonWord s t)
    (hw : w.CouponFree) :
    (∃! g : RibbonTangleHom C s t, w.RealizesTangle g) ↔ ∃! g : RibbonGraphHom C s t, w.Realizes g := by
  constructor
  · rintro ⟨g, hg, uniq⟩
    refine ⟨g.toRibbonGraphHom, (w.realizesTangle_iff g).mp hg, ?_⟩
    intro k hk
    obtain ⟨tangle, rfl, ht⟩ := hk.exists_tangle hw
    exact congrArg RibbonTangleHom.toRibbonGraphHom (uniq tangle ht)
  · rintro ⟨g, hg, uniq⟩
    obtain ⟨k, rfl, hk⟩ := hg.exists_tangle hw
    exact ⟨k, hk, fun j hj ↦ RibbonTangleHom.toRibbonGraphHom_injective
      (uniq _ ((w.realizesTangle_iff j).mp hj))⟩

/-- The stack predicate in the tangle presentation agrees with the stack predicate in graphs. -/
theorem exists_stacked_tangle_iff (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C t u)
    (g : RibbonTangleHom C s u) :
    (∃ K : ColoredRibbonTangle C s u, Nonempty (StackedRepresentative G.val H.val K.val) ∧
      Quotient.mk _ K = g) ↔
    ∃ K : ColoredRibbonSurface C s u, Nonempty (StackedRepresentative G.val H.val K) ∧
      K.isotopyClass = g.toRibbonGraphHom := by
  constructor
  · rintro ⟨K, hs, rfl⟩
    exact ⟨K.val, hs, rfl⟩
  · rintro ⟨K, ⟨S⟩, hk⟩
    have hc : K.surface.coupons = 0 := by rw [S.coupons_eq, G.property, H.property]
    exact ⟨⟨K, hc⟩, ⟨S⟩, RibbonTangleHom.toRibbonGraphHom_injective hk⟩

/-- The juxtaposition predicate in the tangle presentation agrees with the one in graphs. -/
theorem exists_juxtaposed_tangle_iff (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C u v)
    (g : RibbonTangleHom C (s ++ u) (t ++ v)) :
    (∃ K : ColoredRibbonTangle C (s ++ u) (t ++ v), IsJuxtaposition G.val H.val K.val ∧
      Quotient.mk _ K = g) ↔
    ∃ K : ColoredRibbonSurface C (s ++ u) (t ++ v), IsJuxtaposition G.val H.val K ∧
      K.isotopyClass = g.toRibbonGraphHom := by
  constructor
  · rintro ⟨K, hj, rfl⟩
    exact ⟨K.val, hj, rfl⟩
  · rintro ⟨K, ⟨J⟩, hk⟩
    have hc : K.surface.coupons = 0 := by rw [J.coupons_eq, G.property, H.property]
    exact ⟨⟨K, hc⟩, ⟨J⟩, RibbonTangleHom.toRibbonGraphHom_injective hk⟩

theorem _root_.Turaev94.RibbonWord.realizesTangle_id (s : List (SignedColor C)) :
    (RibbonWord.id s).RealizesTangle (Quotient.mk _ (verticalTangle s)) :=
  ⟨verticalTangle s, verticalProjection s, verticalSlicing s, rfl, .refl _⟩

end Turaev94.RibbonGraphs
