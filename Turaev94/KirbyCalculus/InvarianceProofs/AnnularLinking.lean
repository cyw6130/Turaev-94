/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LinkHomotopy
public import Turaev94.KirbyCalculus.InvarianceProofs.FramedUnion

/-!
# Linking of parallel curves in an annular chart

Two disjoint radial levels can move simultaneously from the boundary toward the
core. The parameter remains periodic across the angular seam throughout this
motion. The result applies to the full width of the embedded ribbon, including
the prescribed push-offs in a framed union.
-/

@[expose] public section

namespace Turaev94

open RibbonGraphs KirbyCalculus Set Function Real
open scoped ContDiff

namespace RibbonGraphs.Annulus

/-- The circle at radial level r, traversed in increasing chart angle. -/
def parallelCurve (A : Annulus) (r : Icc (0 : ℝ) 1) : PeriodicSpaceCurve where
  point s := A.param (s,r)
  smooth := A.smooth.comp (contDiff_id.prodMk contDiff_const)
  periodic := A.periodic _ r.property

theorem disjoint_parallelCurve {A : Annulus} {r s : Icc (0 : ℝ) 1} (hrs : r ≠ s) :
    Disjoint (range (A.parallelCurve r).point) (range (A.parallelCurve s).point) := by
  apply disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,he⟩
  obtain ⟨u',hu,eu⟩ := (A.periodic _ r.property).exists_mem_Ico₀ zero_lt_one u
  obtain ⟨v',hv,ev⟩ := (A.periodic _ s.property).exists_mem_Ico₀ zero_lt_one v
  have eq := A.embedding (x₁ := (v',s.val)) ⟨hv,s.property⟩
    (x₂ := (u',r.val)) ⟨hu,r.property⟩ (ev.symm.trans (he.trans eu))
  exact hrs (Subtype.ext (congrArg Prod.snd eq).symm)

/-- The Gauss integral of two radial parallels. -/
noncomputable def parallelLinkingIntegral (A : Annulus) (r s : Icc (0 : ℝ) 1) (hrs : r ≠ s) : ℝ :=
  (A.parallelCurve r).gaussLinkingIntegral (A.parallelCurve s) (disjoint_parallelCurve hrs)

/-- Any two ordered pairs of distinct radial levels deform to each other
through pairs of disjoint parametrized curves. -/
theorem linkHomotopic_parallelCurves (A : Annulus) {r₀ s₀ r₁ s₁ : Icc (0 : ℝ) 1}
    (h₀ : r₀ < s₀) (h₁ : r₁ < s₁) :
    PeriodicSpaceCurve.LinkHomotopic (A.parallelCurve r₀) (A.parallelCurve s₀)
      (A.parallelCurve r₁) (A.parallelCurve s₁) := by
  let level (a b : Icc (0 : ℝ) 1) (t : ℝ) := (1 - smoothTransition t)*a + smoothTransition t*b
  have range_level (a b) (t : ℝ) : level a b t ∈ Icc (0 : ℝ) 1 := by
    have lo := smoothTransition.nonneg t
    have hi := sub_nonneg.mpr (smoothTransition.le_one t)
    refine ⟨add_nonneg (mul_nonneg hi a.property.1) (mul_nonneg lo b.property.1),?_⟩
    calc
      _ ≤ (1 - smoothTransition t) * 1 + smoothTransition t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left a.property.2 hi) (mul_le_mul_of_nonneg_left b.property.2 lo)
      _ = 1 := by ring
  let curve (a b : Icc (0 : ℝ) 1) (u : ℝ × ℝ) := A.param (u.2,level a b u.1)
  have smooth (a b) : ContDiff ℝ ∞ (curve a b) := by
    apply A.smooth.comp
    apply contDiff_snd.prodMk
    unfold level
    fun_prop
  have period (a b t) : Periodic (fun u ↦ curve a b (t,u)) 1 :=
    A.periodic _ (range_level a b t)
  have sep (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      Disjoint (range fun u ↦ curve r₀ r₁ (t,u)) (range fun u ↦ curve s₀ s₁ (t,u)) := by
    let r : Icc (0 : ℝ) 1 := ⟨_,range_level r₀ r₁ t⟩
    let s : Icc (0 : ℝ) 1 := ⟨_,range_level s₀ s₁ t⟩
    apply disjoint_parallelCurve (A := A) (r := r) (s := s)
    apply ne_of_lt
    change (1 - smoothTransition t)*r₀.val + smoothTransition t*r₁.val < _
    have ha : r₀.val < s₀.val := h₀
    have hb : r₁.val < s₁.val := h₁
    change _ < (1 - smoothTransition t)*s₀.val + smoothTransition t*s₁.val
    by_cases ht : smoothTransition t = 0
    · simpa only [ht,sub_zero,one_mul,zero_mul,add_zero]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr (smoothTransition.le_one t)))
        (mul_lt_mul_of_pos_left hb (lt_of_le_of_ne (smoothTransition.nonneg t) (Ne.symm ht)))
  let H (a b) : (A.parallelCurve a).Homotopy (A.parallelCurve b) := {
    point := curve a b
    smooth := smooth a b
    periodic := period a b
    start u := by simp [curve,level,parallelCurve]
    finish u := by simp [curve,level,parallelCurve] }
  exact ⟨H r₀ r₁,H s₀ s₁,sep⟩

/-- Interpolating the radii preserves the Gauss integral for every ordered pair
of distinct parallels. In particular one can replace a boundary by a thin push-off. -/
theorem parallelLinkingIntegral_eq (A : Annulus) {r₀ s₀ r₁ s₁ : Icc (0 : ℝ) 1}
    (h₀ : r₀ < s₀) (h₁ : r₁ < s₁) :
    A.parallelLinkingIntegral r₁ s₁ h₁.ne = A.parallelLinkingIntegral r₀ s₀ h₀.ne :=
  (A.linkHomotopic_parallelCurves h₁ h₀).gaussLinkingIntegral_eq _ _

/-- Applying an ambient isotopy to the annulus preserves the integral at all
pairs of distinct radial levels. -/
theorem parallelLinkingIntegral_mapAnnulus (A : Annulus) (J : SpaceIsotopy)
    (r s : Icc (0 : ℝ) 1) (hrs : r ≠ s) :
    (J.mapAnnulus A).parallelLinkingIntegral r s hrs = A.parallelLinkingIntegral r s hrs :=
  PeriodicSpaceCurve.gaussLinkingIntegral_map _ _ (disjoint_parallelCurve hrs) J

end RibbonGraphs.Annulus
end Turaev94
