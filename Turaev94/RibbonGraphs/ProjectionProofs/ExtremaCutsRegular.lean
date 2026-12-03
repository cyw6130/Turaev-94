/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.OrderedSheets

/-!
# Continuation of the regular portion of a singular cut

Compactness of the closed strand parameter intervals turns a germ at each
point of a level into a statement on the neighboring levels. The angular
shift at an annular seam is included. An ordinary cut can then be followed
in a horizontal range whose membership is locally constant at the fiber.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

namespace RibbonSurface

variable {k l : ℕ} (P : RibbonSurface k l)

/-- Fiberwise neighborhood induction, in real lifts at the annular seam. -/
theorem eventually_forall_corePoint_of_germ {z : ℝ} (Q : P.CorePoint → Prop)
    (germ : ∀ p : P.CorePoint, (P.location p).2 = z →
      ∀ᶠ u in 𝓝 p.2.val, ∀ h : P.AdmissibleParameter p.1 u, Q (P.corePointAt p.1 u h)) :
    ∀ᶠ w in 𝓝 z, ∀ p : P.CorePoint, (P.location p).2 = w → Q p := by
  let J := Icc (0 : ℝ) 1
  have near (r : P.Strand) : ∀ᶠ w in 𝓝 z, ∀ v : J, P.heightFunction r v = w →
      Q (P.corePointAt r v (P.admissibleParameter_of_mem_Icc r v.property)) := by
    have closed : IsClosedMap (fun v : J ↦ P.heightFunction r v) :=
      ((P.contDiff_projectedCore r).snd.continuous.comp continuous_subtype_val).isClosedMap
    apply closed.eventually_nhds_fiber
    intro v hv
    let adm := P.admissibleParameter_of_mem_Icc r v.property
    let p := P.corePointAt r v adm
    have hz := (congrArg Prod.snd (P.location_corePointAt r v adm)).trans hv
    obtain ⟨j,hj,_,shift⟩ := P.exists_coreParam_shift r v adm
    have tends : Tendsto (fun a : J ↦ a.val + j) (𝓝 v) (𝓝 p.2.val) :=
      hj ▸ (continuous_subtype_val.add continuous_const).continuousAt
    filter_upwards [tends.eventually (germ p hz)] with a ha
    obtain ⟨h,eq⟩ := shift a (P.admissibleParameter_of_mem_Icc r a.property)
    exact eq ▸ ha h
  filter_upwards [eventually_all.mpr near] with w hw p hp
  rw [← P.corePointAt_self p]
  exact hw p.1 ⟨p.2.val,P.coreParam_mem_Icc p⟩ hp

end RibbonSurface

namespace StandardProjection.CutContext

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Transport a regular sublist of a level into a possibly different horizontal
range. The range must include exactly the same germs on the central fiber. -/
theorem eventually_exists_in_range {z : ℝ} {A B : Set ℝ} (L : CutContext G z A)
    (inter : ∀ p ∈ L.points, G.surface.InteriorParameter p)
    (stable : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      ∀ᶠ u in 𝓝 p.2.val, (G.surface.projectedCore p.1 u).1 ∈ B ↔ p ∈ L.points) :
    ∀ᶠ w in 𝓝 z, ∃ M : CutContext G w B, M.colors = L.colors := by
  let P := G.surface
  let p (i : Fin L.points.length) := L.points[i]
  have mem i : p i ∈ L.points := List.getElem_mem i.isLt
  have lev i : (P.location (p i)).2 = z := ((L.complete _).mp (mem i)).1
  have branches i := P.exists_regular_height_branch (p i) (inter _ (mem i)) (L.regular _ (mem i))
  dsimp only at branches
  simp only [lev] at branches
  choose f fz cont _ left near using branches
  let pic i w := P.projectedCore (p i).1 (f i w)
  have atZ i : pic i z = P.location (p i) := congrArg (P.projectedCore (p i).1) (fz i)
  have inside i : ∀ᶠ w in 𝓝 z, (pic i w).1 ∈ B := by
    have toParam : Tendsto (f i) (𝓝 z) (𝓝 (p i).2.val) := fz i ▸ cont i
    exact (toParam.eventually (stable _ (lev i))).mono fun _ h ↦ h.mpr (mem i)
  have ordered (i j : Fin L.points.length) :
      ∀ᶠ w in 𝓝 z, i < j → (pic i w).1 < (pic j w).1 := by
    by_cases hij : i < j
    · have cx i : ContinuousAt (fun w ↦ (pic i w).1) z :=
        (P.contDiff_projectedCore _).fst.continuous.continuousAt.comp (cont i)
      apply ((cx i).eventually_lt (cx j) ?_).mono (fun _ h _ ↦ h)
      rw [atZ,atZ]
      exact List.pairwise_iff_getElem.mp L.ordered i j i.isLt j.isLt hij
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  let Q (q : P.CorePoint) := (P.location q).1 ∈ B → ∃ i,
    P.coreCurve q.1 q.2.val = P.coreCurve (p i).1 (f i (P.location q).2)
  have exhaust := P.eventually_forall_corePoint_of_germ Q (z := z) (by
    intro q hq
    by_cases memq : q ∈ L.points
    · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp memq
      let i : Fin L.points.length := ⟨j,hj⟩
      filter_upwards [left i] with u hu h _
      refine ⟨i,?_⟩
      rw [P.location_corePointAt]
      refine (P.coreCurve_corePointAt (p i).1 u h).trans ?_
      exact congrArg (P.coreCurve (p i).1) hu.symm
    · filter_upwards [stable q hq] with u hu h hit
      rw [P.location_corePointAt] at hit
      exact (memq (hu.mp hit)).elim)
  filter_upwards [exhaust,eventually_all.mpr near,eventually_all.mpr inside,
    eventually_all.mpr fun i ↦ eventually_all.mpr (ordered i)] with w ex hw hb ho
  let g i := P.corePointAt (p i).1 (f i w) (hw i).2.1
  have loc i : P.location (g i) = pic i w := P.location_corePointAt ..
  have vel i : P.tangent (g i) = deriv (P.projectedCore (p i).1) (f i w) := P.tangent_corePointAt ..
  have reg i : (P.tangent (g i)).2 ≠ 0 := vel i ▸ (hw i).2.2.1
  let M : CutContext G w B := {
    points := List.ofFn g
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        rw [loc]
        exact ⟨(hw i).1,hb i⟩
      · rintro ⟨hq,hB⟩
        obtain ⟨i,he⟩ := ex q hq hB
        rw [hq] at he
        exact ⟨i,P.injective_corePoint ((P.coreCurve_corePointAt ..).trans he.symm)⟩
    ordered := List.pairwise_ofFn.mpr fun {i j} hij ↦ by
      change (P.location (g i)).1 < (P.location (g j)).1
      rw [loc,loc]
      exact ho i j hij
    regular := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact reg i }
  refine ⟨M,List.ext_getElem (by simp [M,colors]) ?_⟩
  intro j hj hj'
  simp only [M,colors,List.getElem_map,List.getElem_attach,List.getElem_ofFn]
  let i : Fin L.points.length := ⟨j,by simpa [colors] using hj'⟩
  change regularColor G (g i) _ = regularColor G (p i) _
  unfold regularColor
  rw [vel i,show (g i).1 = (p i).1 from rfl]
  exact if_congr (hw i).2.2.2 rfl rfl

end StandardProjection.CutContext

end Turaev94.RibbonGraphs
