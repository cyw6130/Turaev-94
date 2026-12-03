/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendSurface
public import Turaev94.RibbonGraphs.RealizationProofs.BendProjection

/-!
# The standard planar projection of the reparameterized bend

The projected horizontal coordinate of the new core is affine and injective. Its
height is a quadratic with exactly one nondegenerate extremum.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SlicedBend

open RibbonGraphs CategoryTheory Set Filter StandardProjection
open scoped Topology

noncomputable section

open _root_.Turaev94.RibbonGraphs.QuadraticBend (coreHeight coreHeight_derivative)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
variable {f z : ℝ} (chart : ∀ (i : Fin G.surface.bands) (v : ℝ),
  G.surface.projectedCore (.inl i) v = (3/2 + f*(1/2)*(2*v-1), coreHeight f z v))

include chart

theorem heightFunction_eq (i : Fin G.surface.bands) :
    G.surface.heightFunction (.inl i) = coreHeight f z :=
  funext fun v ↦ congrArg Prod.snd (chart i v)

theorem tangent_eq (i : Fin G.surface.bands) (v : {x : ℝ // x ∈ Icc 0 1}) :
    G.surface.tangent ⟨.inl i, v⟩ = (f, f*(v.val-1/2)) := by
  change deriv (G.surface.projectedCore (.inl i)) v.val = _
  rw [funext (chart i)]
  have hx : HasDerivAt (fun v : ℝ => 3/2+f*(1/2)*(2*v-1)) f v.val := by
    convert (((((hasDerivAt_id v.val).const_mul 2).sub_const 1).const_mul (f*(1/2))).const_add (3/2:ℝ)) using 1
    dsimp
    ring
  exact (HasDerivAt.prodMk hx (coreHeight_derivative f z v.val)).deriv

theorem location_injective (hf : f ≠ 0) (hb : G.surface.bands = 1) (ha : G.surface.annuli = 0) :
    Function.Injective G.surface.location := by
  rintro ⟨i|a,v⟩ ⟨j|b,w⟩ h
  · have hi : i = j := Fin.ext (by omega)
    subst j
    change G.surface.projectedCore (.inl i) v.val = G.surface.projectedCore (.inl i) w.val at h
    rw [chart,chart] at h
    have hx := congrArg Prod.fst h
    dsimp at hx
    obtain rfl : v = w := Subtype.ext (by apply mul_left_cancel₀ hf; linarith)
    rfl
  · exact Fin.elim0 (b.cast ha)
  · exact Fin.elim0 (a.cast ha)
  · exact Fin.elim0 (a.cast ha)

/-- The one-band planar diagram has no projected coincidences. -/
def projection (hf : f ≠ 0) (hb : G.surface.bands = 1) (ha : G.surface.annuli = 0)
    (hc : G.surface.coupons = 0) (bb : ∀ i, (G.surface.band i).IsBlackboard) : StandardProjection G where
  frame q := Fin.elim0 (q.cast hc)
  flat q := Fin.elim0 (q.cast hc)
  disjoint_frames q := Fin.elim0 (q.cast hc)
  band_blackboard := bb
  annulus_blackboard a := Fin.elim0 (a.cast ha)
  coupon_blackboard q := Fin.elim0 (q.cast hc)
  regular := by
    rintro ⟨i|a,v⟩
    · rw [tangent_eq chart i v]
      exact fun h => hf (congrArg Prod.fst h)
    · exact Fin.elim0 (a.cast ha)
  separated_depth p q hp h := (hp (location_injective chart hf hb ha h)).elim
  double_points p q _ h := (lt_irrefl _ ((location_injective chart hf hb ha h.1) ▸ h.2)).elim
  transverse p q h := (lt_irrefl _ ((location_injective chart hf hb ha h.1) ▸ h.2)).elim
  interior_crossings p q h := (lt_irrefl _ ((location_injective chart hf hb ha h.1) ▸ h.2)).elim
  coupon_contacts _ q := Fin.elim0 (q.cast hc)

end

end Turaev94.RibbonGraphs.SlicedBend
