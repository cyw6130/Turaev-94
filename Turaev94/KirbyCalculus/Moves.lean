/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.SurgeryPair
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Separated Kirby circles

In the special moves of Turaev II.3.1 a new component is a round unknot
whose spanning disk misses the rest of the diagram, including its colored
graph. The two possible framing coefficients are +1 and −1.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory RibbonGraphs Set

variable {m : ℕ}

/-- The two framings of a separated Kirby circle (II.3.1). -/
inductive KirbySign where
  | positive
  | negative

/-- Absolute framing of a separated Kirby circle. -/
def KirbySign.framing : KirbySign → ℤ
  | .positive => 1
  | .negative => -1

namespace FramedLinkDiagram

/-- The parameter on an original component after inserting a new component zero. -/
def includedParameter (a : LinkParameter m) : LinkParameter (m + 1) := (a.1.succ, a.2)

theorem new_or_old (a : LinkParameter (m + 1)) :
    (∃ t, a = (0,t)) ∨ ∃ b, a = includedParameter b := by
  obtain ⟨i,t⟩ := a
  cases i using Fin.cases with
  | zero => exact Or.inl ⟨t,rfl⟩
  | succ j => exact Or.inr ⟨(j,t),rfl⟩

/-- Insert a separated round circle as component zero and shift the original component labels. -/
noncomputable def insertKirbyCircle (D : FramedLinkDiagram m) (sign : KirbySign)
    (center : ℂ) (radius : ℝ) (hr : 0 < radius)
    (outside : ∀ a : LinkParameter m, radius < dist (D.projected a) center) :
    FramedLinkDiagram (m + 1) := by
  let P : LinkProjection (m + 1) := {
    plane := Fin.cons (circleMap center radius) D.plane
    depth := Fin.cons (fun _ ↦ 0) D.depth
    smooth_plane := Fin.cases (contDiff_circleMap _ _) D.smooth_plane
    smooth_depth := Fin.cases contDiff_const D.smooth_depth
    periodic_plane := Fin.cases (periodic_circleMap _ _) D.periodic_plane
    periodic_depth := Fin.cases (fun _ ↦ rfl) D.periodic_depth
    regular := Fin.cases (fun _ ↦ deriv_circleMap_ne_zero hr.ne') D.regular }
  have hsep (t : Ico (0 : ℝ) (2 * Real.pi)) (b : LinkParameter m) :
      P.projected (0,t) ≠ P.projected (includedParameter b) := by
    change circleMap center radius t.val ≠ D.projected b
    intro he
    have h := Metric.mem_sphere.mp (circleMap_mem_sphere center hr.le t.val)
    rw [he] at h
    exact (outside b).ne' h
  have hcoinc {a b : LinkParameter (m + 1)} (hne : a ≠ b)
      (he : P.projected a = P.projected b) :
      ∃ x y, a = includedParameter x ∧ b = includedParameter y := by
    obtain ⟨t,rfl⟩ | ⟨x,rfl⟩ := new_or_old a
    · obtain ⟨u,rfl⟩ | ⟨y,rfl⟩ := new_or_old b
      · exact (hne (Prod.ext rfl (Subtype.ext (injOn_circleMap_of_abs_sub_le' hr.ne'
          (by rw [sub_zero]) t.property u.property he)))).elim
      · exact (hsep t y he).elim
    · obtain ⟨u,rfl⟩ | ⟨y,rfl⟩ := new_or_old b
      · exact (hsep u x he.symm).elim
      · exact ⟨x,y,rfl,rfl⟩
  have hcross {a b : LinkParameter (m + 1)} (h : (a,b) ∈ P.crossings) :
      ∃ x y, (x,y) ∈ D.crossings ∧ a = includedParameter x ∧ b = includedParameter y := by
    have hne : a ≠ b := fun he ↦ by
      subst b
      exact lt_irrefl _ h.2
    obtain ⟨x,y,rfl,rfl⟩ := hcoinc hne h.1
    exact ⟨x,y,h,rfl,rfl⟩
  refine {
    toLinkProjection := P
    framing := Fin.cons sign.framing D.framing
    embedded := ?_
    double_points := ?_
    transverse := ?_
    finite_crossings := ?_ }
  · intro a b he
    by_contra hne
    have hp : P.projected a = P.projected b :=
      Complex.ext (congrArg Prod.fst he) (congrArg (fun v ↦ v.2.2) he)
    obtain ⟨x,y,rfl,rfl⟩ := hcoinc hne hp
    exact hne (congrArg includedParameter (D.embedded he))
  · intro a b c hne hab hac
    obtain ⟨x,y,rfl,rfl⟩ := hcoinc hne hab
    by_cases hc : c = includedParameter x
    · exact Or.inl hc
    obtain ⟨x',z,hx,rfl⟩ := hcoinc (Ne.symm hc) hac
    exact (D.double_points x y z (fun h ↦ hne (congrArg includedParameter h)) hab hac).imp
      (congrArg includedParameter) (congrArg includedParameter)
  · rintro ⟨a,b⟩ h
    obtain ⟨x,y,hxy,rfl,rfl⟩ := hcross h
    exact D.transverse (x,y) hxy
  · refine (D.finite_crossings.image (Prod.map includedParameter includedParameter)).subset ?_
    rintro ⟨a,b⟩ h
    obtain ⟨x,y,hxy,rfl,rfl⟩ := hcross h
    exact ⟨(x,y),hxy,rfl⟩

@[simp]
theorem framing_insertKirbyCircle_zero (D : FramedLinkDiagram m) (s : KirbySign)
    (c : ℂ) (r : ℝ) (hr h) : (D.insertKirbyCircle s c r hr h).framing 0 = s.framing := rfl

@[simp]
theorem framing_insertKirbyCircle_succ (D : FramedLinkDiagram m) (s : KirbySign)
    (c : ℂ) (r : ℝ) (hr h) (i : Fin m) :
    (D.insertKirbyCircle s c r hr h).framing i.succ = D.framing i := rfl

end FramedLinkDiagram

namespace SurgeryPair

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- A disk in the picture plane whose closed cylinder misses both original pieces of the pair. -/
structure SeparatedDisk (P : SurgeryPair C m) where
  center : ℂ
  radius : ℝ
  positive : 0 < radius
  outside_link : ∀ a : LinkParameter m, radius < dist (P.link.projected a) center
  outside_graph : ∀ p ∈ P.graph.surface.support, radius < dist (⟨p.1,p.2.2⟩ : ℂ) center

/-- Compactness supplies a separated disk for every surgery pair, including an empty pair. -/
theorem nonempty_separatedDisk (P : SurgeryPair C m) : Nonempty P.SeparatedDisk := by
  let picture (p : Space) : ℂ := ⟨p.1,p.2.2⟩
  let region : Set ℂ := (⋃ i, P.link.plane i '' Icc (0 : ℝ) (2 * Real.pi)) ∪
    picture '' P.graph.surface.support
  have hpic : Continuous picture := by
    simp only [picture, Complex.mk_eq_add_mul_I]
    fun_prop
  have compact : IsCompact region := (isCompact_iUnion fun i ↦
      isCompact_Icc.image (P.link.smooth_plane i).continuous).union
    (P.graph.surface.isCompact.image hpic)
  obtain ⟨b,hb,hr⟩ := compact.isBounded.subset_closedBall_lt 0 0
  let center : ℂ := ↑(b + 2)
  have hc : dist center 0 = b + 2 := by
    change dist ((b+2 : ℝ) : ℂ) 0 = b + 2
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have outside (w : ℂ) (hw : w ∈ region) : 1 < dist w center := by
    have hwb : dist w 0 ≤ b := Metric.mem_closedBall.mp (hr hw)
    have h := dist_triangle center w 0
    rw [hc, dist_comm center w] at h
    linarith
  refine ⟨⟨center, 1, zero_lt_one, ?_, ?_⟩⟩
  · intro a
    exact outside _ (Or.inl (mem_iUnion.mpr ⟨a.1, a.2.val, ⟨a.2.property.1,a.2.property.2.le⟩,rfl⟩))
  · intro p hp
    exact outside _ (Or.inr ⟨p,hp,rfl⟩)

/-- The inverse special Kirby move along a disk in the complement of the diagram. -/
noncomputable def insertKirbyCircle (P : SurgeryPair C m) (disk : P.SeparatedDisk)
    (sign : KirbySign) : SurgeryPair C (m + 1) where
  link := P.link.insertKirbyCircle sign disk.center disk.radius disk.positive disk.outside_link
  graph := P.graph
  disjoint := by
    rw [Set.disjoint_left]
    intro p hp hg
    obtain ⟨⟨i,t⟩,rfl⟩ := hp
    cases i using Fin.cases with
    | zero =>
      have ho := disk.outside_graph _ hg
      change disk.radius < dist (circleMap disk.center disk.radius t.val) disk.center at ho
      exact ho.ne' (Metric.mem_sphere.mp (circleMap_mem_sphere _ disk.positive.le _))
    | succ j => exact Set.disjoint_left.mp P.disjoint ⟨(j,t),rfl⟩ hg

end SurgeryPair

end Turaev94.KirbyCalculus
