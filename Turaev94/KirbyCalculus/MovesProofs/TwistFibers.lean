/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.VerticalComponents
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods

/-!
# Algebraic strand counts on the middle disk

Every prescribed position on the middle disk comes with a unique angular
parameter on one component. The derivative of height distinguishes an
upward passage from a downward passage, even if a component traverses the
disk several times in opposite directions.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function Real Filter Topology

/-- Central height of the twist window. -/
noncomputable def TwistCylinder.midHeight (U : TwistCylinder) := (U.bottom+U.top)/2
theorem TwistCylinder.midHeight_mem (U : TwistCylinder) : U.midHeight ∈ Ioo U.bottom U.top := by
  unfold midHeight
  constructor <;> linarith [U.height_pos]

namespace VerticalStrands

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {U : TwistCylinder} (V : VerticalStrands P U)

/-- The intersection of the specified vertical fiber with the middle disk. -/
noncomputable def middlePoint (a : Fin V.linkStrands) : Space := ((V.position a).re,(V.position a).im,U.midHeight)

theorem middlePoint_mem_window (a : Fin V.linkStrands) : V.middlePoint a ∈ U.window := by
  refine ⟨?_,Ioo_subset_Icc_self U.midHeight_mem⟩
  change ‖V.position a - U.center‖ ≤ _
  rw [← dist_eq_norm]
  linarith [V.link_inside a,U.radius_pos]

theorem middlePoint_mem_range (a : Fin V.linkStrands) : V.middlePoint a ∈ range P.link.lifted :=
  (V.link_section _ (V.middlePoint_mem_window a)).mpr ⟨a,Complex.eta _⟩

/-- Angular parameter of the crossing of the middle disk, in the link's
chosen half-open fundamental domain. -/
noncomputable def middleParameter (a : Fin V.linkStrands) : LinkParameter m :=
  (V.middlePoint_mem_range a).choose

@[simp] theorem lifted_middleParameter (a : Fin V.linkStrands) : P.link.lifted (V.middleParameter a) = V.middlePoint a :=
  (V.middlePoint_mem_range a).choose_spec

/-- Strand indices belonging to a specified surgery component. -/
abbrev ComponentStrand (i : Fin m) := {a : Fin V.linkStrands // (V.middleParameter a).1 = i}

theorem curve_middleParameter {i : Fin m} (a : V.ComponentStrand i) :
    P.link.curve i (V.middleParameter a.val).2 = V.middlePoint a.val := by
  obtain ⟨a,ha⟩ := a
  subst i
  exact V.lifted_middleParameter a

theorem exists_componentStrand_iff {i : Fin m} {u : ℝ} (hu : u ∈ Ico 0 (2*π)) :
    (∃ a : V.ComponentStrand i, (V.middleParameter a.val).2.val = u) ↔
      P.link.curve i u ∈ U.window ∧ (P.link.curve i u).2.2 = U.midHeight := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [V.curve_middleParameter a]
    exact ⟨V.middlePoint_mem_window _,rfl⟩
  · rintro ⟨hw,hz⟩
    obtain ⟨a,eq⟩ := (V.link_section _ hw).mp (P.link.range_curve_subset_range_lifted i (mem_range_self u))
    have e : P.link.lifted (i,⟨u,hu⟩) = V.middlePoint a := by
      change P.link.curve i u = _
      have x := congrArg Complex.re eq
      have y := congrArg Complex.im eq
      exact Prod.ext x (Prod.ext y hz)
    have p := P.link.embedded ((V.lifted_middleParameter a).trans e.symm)
    exact ⟨⟨a,congrArg Prod.fst p⟩,congrArg (fun y : LinkParameter m ↦ y.2.val) p⟩

theorem middleParameter_injective {i : Fin m} :
    Injective (fun a : V.ComponentStrand i ↦ (V.middleParameter a.val).2.val) := by
  intro a b e
  have pts := (V.curve_middleParameter a).symm.trans ((congrArg (P.link.curve i) e).trans (V.curve_middleParameter b))
  exact Subtype.ext (V.position_injective (Complex.ext (congrArg Prod.fst pts) (congrArg (fun p : Space ↦ p.2.1) pts)))

theorem tangent_middleParameter {i : Fin m} (a : V.ComponentStrand i) :
    let u := (V.middleParameter a.val).2.val
    (∀ᶠ v in 𝓝 u, (⟨(P.link.curve i v).1,(P.link.curve i v).2.1⟩ : ℂ) = V.position a.val) ∧
      deriv (fun v ↦ (P.link.curve i v).2.2) u ≠ 0 :=
  V.eventually_eq_position_and_deriv_height_ne _ _ _ (by rw [V.curve_middleParameter a]; rfl)
    (by rw [V.curve_middleParameter a]; exact U.midHeight_mem)

/-- The signed count of the chosen component's passages through the disk,
with an upward traversal counted positively. -/
noncomputable def algebraicStrands (i : Fin m) : ℤ := by
  classical
  exact ∑ a : V.ComponentStrand i,
    if 0 < deriv (fun u ↦ (P.link.curve i u).2.2) (V.middleParameter a.val).2.val then 1 else -1

end VerticalStrands
end Turaev94.KirbyCalculus
