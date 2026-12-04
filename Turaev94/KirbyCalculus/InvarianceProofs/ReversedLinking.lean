/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LinkHomotopy
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Changing the angular coordinates of a link

Simultaneously reversing the two circles preserves their linking number. In a
regular drawing reflection of the parameter square preserves the ordered area
of the two tangents. Positive degree-one changes of angle interpolate to the
identity even when the intermediate diagrams are singular.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.PeriodicSpaceCurve

open RibbonGraphs Set Function Real Filter Topology
open scoped ContDiff

/-- Traverse the angular interval in the opposite direction. -/
def reverse (a : PeriodicSpaceCurve) : PeriodicSpaceCurve where
  point t := a.point (1-t)
  smooth := a.smooth.comp (contDiff_const.sub contDiff_id)
  periodic t := by
    change a.point (1-(t+1)) = a.point (1-t)
    rw [show 1-(t+1) = (1-t)-1 by ring,a.periodic.sub_eq]

theorem LinkHomotopic.reverse {a b c d : PeriodicSpaceCurve} (h : LinkHomotopic a b c d) :
    LinkHomotopic a.reverse b.reverse c.reverse d.reverse := by
  obtain ⟨F,G,sep⟩ := h
  let rev {u v : PeriodicSpaceCurve} (H : u.Homotopy v) : u.reverse.Homotopy v.reverse := {
    point z := H.point (z.1,1-z.2)
    smooth := H.smooth.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
    periodic t s := by
      change H.point (t,1-(s+1)) = _
      rw [show 1-(s+1) = (1-s)-1 by ring]
      exact (H.periodic t).sub_eq _
    start s := H.start _
    finish s := H.finish _ }
  exact ⟨rev F,rev G,fun t ht ↦ (sep t ht).mono
    (by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩) (by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩)⟩

private abbrev Plane := Fin 2 → ℝ

private def reflectSquare : Plane ↪ Plane := ⟨fun x ↦ 1-x,fun _ _ h ↦ sub_right_inj.mp h⟩

private theorem reflect_reflect (x : Plane) : reflectSquare (reflectSquare x) = x := by
  change 1-(1-x) = x
  abel

private theorem reflect_mem (x : Plane) : reflectSquare x ∈ Icc 0 1 ↔ x ∈ Icc 0 1 := by
  change 0 ≤ 1-x ∧ 1-x ≤ 1 ↔ _
  simp [Set.mem_Icc,and_comm]

private theorem crossingArea_reverse (f g : PeriodicSpaceCurve) (x : Plane) :
    f.reverse.crossingArea g.reverse x = f.crossingArea g (reflectSquare x) := by
  have d (a : PeriodicSpaceCurve) (t : ℝ) : deriv (picture ∘ a.reverse.point) t =
      -deriv (picture ∘ a.point) (1-t) := deriv_comp_const_sub (picture ∘ a.point) 1 t
  rw [crossingArea,d,d]
  change pictureArea (-_) (-_) = pictureArea _ _
  simp [pictureArea,reflectSquare]
  rfl

/-- Reversing both components preserves the signed mixed crossing count. -/
theorem HasLinkingNumber.reverse {a b : PeriodicSpaceCurve} {n : ℤ} (h : a.HasLinkingNumber b n) :
    a.reverse.HasLinkingNumber b.reverse n := by
  classical
  obtain ⟨c,d,S,hom,regular,rfl⟩ := h
  have mem (x : Plane) : x ∈ S.map reflectSquare ↔ reflectSquare x ∈ S := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      simpa only [reflect_reflect] using hy
    · intro hx
      exact Finset.mem_map.mpr ⟨_,hx,reflect_reflect _⟩
  refine ⟨c.reverse,d.reverse,S.map reflectSquare,hom.reverse,⟨?_,?_,?_⟩,?_⟩
  · intro x
    rw [mem,regular.mem_iff,reflect_mem]
    rfl
  · intro x hx
    have h₀ := regular.interior _ ((mem x).mp hx)
    have hc : Continuous reflectSquare := continuous_const.sub continuous_id
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h₀)] with y hy
    exact (reflect_mem y).mp hy
  · intro x hx
    rw [crossingArea_reverse]
    exact regular.transverse _ ((mem x).mp hx)
  · simp only [Finset.sum_map,crossingArea_reverse,reflect_reflect]

/-- Interpolate two changes of angular parametrization of degree one. -/
theorem linkHomotopic_of_degree_one {a b c d : PeriodicSpaceCurve}
    (sep : Disjoint (range a.point) (range b.point)) (f g : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ s, f (s+1) = f s+1) (pg : ∀ s, g (s+1) = g s+1)
    (ha : ∀ s, a.point (f s) = c.point s) (hb : ∀ s, b.point (g s) = d.point s) :
    LinkHomotopic a b c d := by
  let H {u v : PeriodicSpaceCurve} (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
      (pk : ∀ s, k (s+1) = k s+1) (he : ∀ s, u.point (k s) = v.point s) : u.Homotopy v := {
    point z := u.point ((1-z.1)*z.2 + z.1*k z.2)
    smooth := u.smooth.comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hk.comp contDiff_snd)))
    periodic t s := by
      change u.point ((1-t)*(s+1)+t*k (s+1)) = _
      rw [pk,show (1-t)*(s+1)+t*(k s+1) = ((1-t)*s+t*k s)+1 by ring,u.periodic]
    start s := by simp
    finish s := by simpa using he s }
  exact ⟨H f hf pf ha,H g hg pg hb,fun _ _ ↦ sep.mono
    (by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩) (by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩)⟩

end Turaev94.KirbyCalculus.PeriodicSpaceCurve
