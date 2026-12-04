/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LinkHomotopy
public import Turaev94.KirbyCalculus.InvarianceProofs.ParallelWrithe

/-!
# Linking numbers computed on the angular torus

Move the cuts in the two angular variables away from a finite crossing set.
On the new closed square each angular pair occurs exactly once in the
interior. Converting radians to turns multiplies the two tangent determinants
by a positive factor.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function Real Topology
open scoped ContDiff

noncomputable section

/-- Convert a smooth radian-parametrized curve to a one-periodic spatial curve,
starting at the given phase. -/
def PeriodicSpaceCurve.ofRadians (c : ℝ → Space) (hc : ContDiff ℝ ∞ c) (pc : Periodic c (2*π))
    (phase : ℝ) : PeriodicSpaceCurve where
  point s := c (2*π*s + phase)
  smooth := hc.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  periodic s := by
    dsimp only
    rw [show 2*π*(s+1)+phase = (2*π*s+phase)+2*π by ring,pc _]

private def shiftHomotopy (c : ℝ → Space) (hc : ContDiff ℝ ∞ c) (pc : Periodic c (2*π)) (s : ℝ) :
    (PeriodicSpaceCurve.ofRadians c hc pc 0).Homotopy (PeriodicSpaceCurve.ofRadians c hc pc s) where
  point z := c (2*π*z.2 + z.1*s)
  smooth := hc.comp ((contDiff_const.mul contDiff_snd).add (contDiff_fst.mul contDiff_const))
  periodic t := (PeriodicSpaceCurve.ofRadians c hc pc (t*s)).periodic
  start u := by simp [PeriodicSpaceCurve.ofRadians]
  finish u := by simp [PeriodicSpaceCurve.ofRadians]

private abbrev Torus := Real.Angle × Real.Angle
private abbrev Plane := Fin 2 → ℝ
private instance : Fact (0 < 2*π) := ⟨two_pi_pos⟩

private def angleAt (s x : ℝ) : Real.Angle := ↑(2*π*x+s)
private def angleParameter (s : ℝ) (a : Real.Angle) : ℝ :=
  (AddCircle.equivIco (2*π) 0 (a-(s : Real.Angle))).val / (2*π)

private theorem parameter_mem (s : ℝ) (a : Real.Angle) : angleParameter s a ∈ Ico 0 1 := by
  let v := AddCircle.equivIco (2*π) 0 (a-(s : Real.Angle))
  have h : v.val ∈ Ico (0 : ℝ) (2*π) := by simpa using v.property
  exact ⟨div_nonneg h.1 two_pi_pos.le,(div_lt_one two_pi_pos).mpr h.2⟩

private theorem angleAt_parameter (s : ℝ) (a : Real.Angle) : angleAt s (angleParameter s a) = a := by
  let v := AddCircle.equivIco (2*π) 0 (a-(s : Real.Angle))
  have hv : (v.val : Real.Angle) = a - (s : Real.Angle) := AddCircle.coe_equivIco
  change ((2*π*(v.val/(2*π))+s : ℝ) : Real.Angle) = a
  rw [show 2*π*(v.val/(2*π)) = v.val by field_simp,Real.Angle.coe_add,hv,sub_add_cancel]

private theorem angleAt_injOn (s : ℝ) : InjOn (angleAt s) (Ico 0 1) := by
  intro x hx y hy he
  have bound (z : ℝ) (hz : z ∈ Ico 0 1) : 2*π*z ∈ Ico (0 : ℝ) (0+(2*π)) :=
    ⟨mul_nonneg two_pi_pos.le hz.1,by simpa using mul_lt_of_lt_one_right two_pi_pos hz.2⟩
  change ((2*π*x+s : ℝ) : Real.Angle) = ((2*π*y+s : ℝ) : Real.Angle) at he
  rw [Real.Angle.coe_add,Real.Angle.coe_add,add_left_inj] at he
  exact mul_left_cancel₀ two_pi_pos.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (bound x hx) (bound y hy)).mp he)

private theorem picture_deriv_ofRadians (c : ℝ → Space) (hc : ContDiff ℝ ∞ c)
    (pc : Periodic c (2*π)) (s t : ℝ) :
    deriv (picture ∘ (PeriodicSpaceCurve.ofRadians c hc pc s).point) t =
      (2*π) • deriv (picture ∘ c) (2*π*t+s) := by
  have hp : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  have d := ((hp.comp hc).differentiable (by simp) (2*π*t+s)).hasDerivAt.scomp t
    (((hasDerivAt_id t).const_mul (2*π)).add_const s)
  simpa [PeriodicSpaceCurve.ofRadians,Function.comp_def] using d.deriv

/-- Finite transverse overcrossings on the full radian torus compute the
linking number, regardless of which overcrossings lie at the angular seam. -/
theorem PeriodicParallel.hasLinkingNumber_of_crossings {c : ℝ → Space} (P : PeriodicParallel c)
    (hc : ContDiff ℝ ∞ c) (pc : Periodic c (2*π)) (d : ℝ)
    (sep : Disjoint (range c) (range fun t ↦ P.point (d,t)))
    (S : Finset (Real.Angle × Real.Angle)) (mem : ∀ a, a ∈ S ↔ a ∈ P.overcrossings pc d)
    (reg : ∀ a ∈ S, P.crossingArea pc d a ≠ 0) :
    (PeriodicSpaceCurve.ofRadians c hc pc 0).HasLinkingNumber
      (PeriodicSpaceCurve.ofRadians (fun t ↦ P.point (d,t)) (P.smooth.comp (contDiff_const.prodMk contDiff_id))
        (P.periodic d) 0) (∑ a ∈ S, P.crossingSign pc d a) := by
  classical
  let g (t : ℝ) := P.point (d,t)
  have hg : ContDiff ℝ ∞ g := P.smooth.comp (contDiff_const.prodMk contDiff_id)
  have pg := P.periodic d
  let bad := S.image Prod.fst ∪ S.image Prod.snd
  let : Infinite Real.Angle := (AddCircle.equivIco (2*π) 0).infinite_iff.mpr
    (Set.infinite_coe_iff.mpr (Ico_infinite (by linarith [two_pi_pos])))
  obtain ⟨phase,hphase⟩ := bad.exists_notMem
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective phase
  have free (a : Torus) (ha : a ∈ S) : a.1 ≠ (s : Real.Angle) ∧ a.2 ≠ (s : Real.Angle) :=
    ⟨fun eq ↦ hphase (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,eq.trans hs⟩)),
     fun eq ↦ hphase (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,ha,eq.trans hs⟩))⟩
  let f₁ := PeriodicSpaceCurve.ofRadians c hc pc s
  let g₁ := PeriodicSpaceCurve.ofRadians g hg pg s
  let wrap (x : Plane) : Torus := (angleAt s (x 0),angleAt s (x 1))
  let unwrap (a : Torus) : Plane := ![angleParameter s a.1,angleParameter s a.2]
  have inv (a) : wrap (unwrap a) = a := Prod.ext (angleAt_parameter s a.1) (angleAt_parameter s a.2)
  let emb : Torus ↪ Plane := ⟨unwrap,(show LeftInverse wrap unwrap from inv).injective⟩
  have incl (a) : ∀ j, unwrap a j ∈ Ico 0 1 := by
    intro j
    fin_cases j <;> apply parameter_mem
  have both (x) : f₁.Overcrossing g₁ x ↔ wrap x ∈ P.overcrossings pc d := Iff.rfl
  have area (x) : f₁.crossingArea g₁ x = (2*π)^2 * P.crossingArea pc d (wrap x) := by
    change pictureArea (deriv (picture ∘ (PeriodicSpaceCurve.ofRadians c hc pc s).point) _)
      (deriv (picture ∘ (PeriodicSpaceCurve.ofRadians g hg pg s).point) _) = _
    rw [picture_deriv_ofRadians,picture_deriv_ofRadians]
    change pictureArea (_ • _) (_ • _) = _ * pictureArea (deriv (picture ∘ c) _)
      (deriv (picture ∘ g) _)
    simp [pictureArea]
    ring
  have seam {t : ℝ} (ht : t = 0 ∨ t = 1) : angleAt s t = (s : Real.Angle) := by
    rcases ht with rfl | rfl <;> simp [angleAt,add_comm]
  have int {x : Plane} (hx : x ∈ Icc 0 1) (hold : wrap x ∈ S) :
      ∀ j, x j ∈ Ioo 0 1 := by
    intro j
    have avoid : angleAt s (x j) ≠ (s : Real.Angle) := by
      fin_cases j
      · exact (free _ hold).1
      · exact (free _ hold).2
    exact ⟨lt_of_le_of_ne (hx.1 j) (fun e ↦ avoid (seam (.inl e.symm))),
      lt_of_le_of_ne (hx.2 j) (fun e ↦ avoid (seam (.inr e)))⟩
  have members (x : Plane) : x ∈ S.map emb ↔ x ∈ Icc 0 1 ∧ f₁.Overcrossing g₁ x := by
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨⟨fun j ↦ (incl a j).1,fun j ↦ (incl a j).2.le⟩,
        (both _).mpr (by change wrap (unwrap a) ∈ _; rw [inv]; exact (mem _).mp ha)⟩
    · rintro ⟨hx,ho⟩
      have ha := (mem _).mpr ((both x).mp ho)
      refine Finset.mem_map.mpr ⟨wrap x,ha,?_⟩
      funext j
      apply angleAt_injOn s (incl _ _) ⟨(int hx ha j).1.le,(int hx ha j).2⟩
      fin_cases j
      · exact congrArg Prod.fst (inv (wrap x))
      · exact congrArg Prod.snd (inv (wrap x))
  have regular : f₁.RegularOvercrossings g₁ (S.map emb) := {
    mem_iff := members
    interior x hx := by
      obtain ⟨h₁,h₂⟩ := (members _).mp hx
      have in' := int h₁ ((mem _).mpr ((both _).mp h₂))
      have box := isOpen_set_pi (s := fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) finite_univ (fun _ _ ↦ isOpen_Ioo)
      have sub : univ.pi (fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) ⊆ Icc (0 : Plane) 1 :=
        fun _ hz ↦ ⟨fun j ↦ (hz j (mem_univ _)).1.le,fun j ↦ (hz j (mem_univ _)).2.le⟩
      exact interior_maximal sub box (fun j _ ↦ in' j)
    transverse x hx := by
      rw [area]
      exact mul_ne_zero (pow_ne_zero _ two_pi_pos.ne') (reg _ ((mem _).mpr ((both _).mp ((members _).mp hx).2))) }
  have moved : PeriodicSpaceCurve.LinkHomotopic (PeriodicSpaceCurve.ofRadians c hc pc 0)
      (PeriodicSpaceCurve.ofRadians g hg pg 0) f₁ g₁ := by
    refine ⟨shiftHomotopy c hc pc s,shiftHomotopy g hg pg s,fun t _ ↦ ?_⟩
    change Disjoint (range fun u ↦ c (2*π*u+t*s)) (range fun u ↦ g (2*π*u+t*s))
    exact sep.mono (range_comp_subset_range (fun u : ℝ ↦ 2*π*u+t*s) c)
      (range_comp_subset_range (fun u : ℝ ↦ 2*π*u+t*s) g)
  refine ⟨f₁,g₁,S.map emb,moved,regular,?_⟩
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change (if 0 < f₁.crossingArea g₁ (unwrap a) then _ else _) = _
  simp only [area,inv,mul_pos_iff_of_pos_left (sq_pos_of_pos two_pi_pos),PeriodicParallel.crossingSign]

end
end Turaev94.KirbyCalculus
