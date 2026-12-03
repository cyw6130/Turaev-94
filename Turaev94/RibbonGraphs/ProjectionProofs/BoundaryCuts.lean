/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.BoundaryBranches
import Turaev94.RibbonGraphs.ProjectionProofs.RegularSheets
import Mathlib.Data.List.OfFn

/-!
# Regular cuts near the boundary planes

The inverse branch through each boundary slot describes its whole contribution
to nearby cuts. Compactness on the closed parameter intervals excludes further
branches, including annuli near their angular seams. The intervals of the free
ports determine the horizontal order even for nonvertical core parametrizations.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem freeCorePoint_strictMono (side : Base) :
    StrictMono fun i ↦ (G.location (G.freeCorePoint side i)).1 := by
  intro i j hij
  have lo := (G.freeCorePoint_mem_standardInterval side i).1.2
  have hi := (G.freeCorePoint_mem_standardInterval side j).1.1
  have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  change (G.location (G.freeCorePoint side i)).1 ≤ _ at lo
  change _ ≤ (G.location (G.freeCorePoint side j)).1 at hi
  linarith only [lo,hi,hstep]

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- Every sufficiently close cut on the slab side of a boundary plane exists and
reads exactly its prescribed signed boundary word. -/
theorem eventually_exists_cutContext_boundary (side : Base) :
    ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] side.coordinate,
      ∃ L : CutContext G w univ, L.colors = side.select s t := by
  let P := G.surface
  let n := side.select s.length t.length
  let p := P.freeCorePoint side
  let z := side.coordinate
  choose f cont fz left right adm using P.exists_freeCorePoint_height_inverse side
  let x (i : Fin n) (w : ℝ) := (P.projectedCore (p i).1 (f i w)).1
  have cx (i : Fin n) : ContinuousAt (x i) z :=
    (P.contDiff_projectedCore _).fst.continuous.continuousAt.comp (cont i)
  have ord (i j : Fin n) : ∀ᶠ w in 𝓝 z, i < j → x i w < x j w := by
    by_cases hij : i < j
    · have h : x i z < x j z := by
        dsimp only [x,z]
        rw [fz, fz]
        exact P.freeCorePoint_strictMono side hij
      exact ((cx i).eventually_lt (cx j) h).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  let v (i : Fin n) w := deriv (P.heightFunction (p i).1) (f i w)
  have vz (i : Fin n) : v i z = (P.tangent (p i)).2 := by
    dsimp only [v,z]
    rw [fz]
    exact P.deriv_heightFunction _
  have sign (i : Fin n) : ∀ᶠ w in 𝓝 z, v i w ≠ 0 ∧
      (0 < P.direction (p i).1 * v i w ↔ 0 < P.direction (p i).1 * (P.tangent (p i)).2) := by
    let d := P.direction (p i).1
    have cv : ContinuousAt (v i) z := ((P.contDiff_projectedCore _).snd.continuous_deriv
      (by simp)).continuousAt.comp (cont i)
    have reg := (P.freeCorePoint_tangent side i).1
    have cd : ContinuousAt (fun w ↦ d * v i w) z := continuousAt_const.mul cv
    have dn : d ≠ 0 := by
      change (if _ then (1 : ℝ) else -1) ≠ 0
      split <;> norm_num
    have stable : ∀ᶠ w in 𝓝 z, (0 < d * v i w ↔ 0 < d * v i z) := by
      rcases lt_or_gt_of_ne (mul_ne_zero dn ((vz i) ▸ reg)) with h | h
      · exact (cd.eventually_lt continuousAt_const h).mono fun _ hw ↦
          iff_of_false hw.not_gt h.not_gt
      · exact (continuousAt_const.eventually_lt cd h).mono fun _ hw ↦ iff_of_true hw h
    rw [vz i] at stable
    exact (cv.eventually_ne ((vz i) ▸ reg)).and stable
  have exhaust := P.eventually_height_branches_exhaust p (P.exists_freeCorePoint_eq_of_height_eq side) f left
  have near := exhaust.and
    ((eventually_all.mpr right).and ((eventually_all.mpr sign).and
      (eventually_all.mpr fun i ↦ eventually_all.mpr (ord i))))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, eventually_all.mpr adm]
    with w ⟨exhaust,hr,hs,ho⟩ ha
  let g (i : Fin n) : P.CorePoint := ⟨(p i).1, f i w, ha i⟩
  have reg (i : Fin n) : (P.tangent (g i)).2 ≠ 0 :=
    (P.deriv_heightFunction (g i)) ▸ (hs i).1
  let L : CutContext G w univ := {
    points := List.ofFn g
    ordered := List.pairwise_ofFn.mpr fun {i j} ↦ ho i j
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨hr i,mem_univ _⟩
      · rintro ⟨hq,_⟩
        obtain ⟨i,hi⟩ := exhaust q hq
        exact ⟨i,P.injective_corePoint hi.symm⟩
    regular := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact reg i }
  have color (i : Fin n) : regularColor G (g i) (reg i) =
      P.signedColor G.bandColor (P.freePort side i) := by
    rw [← regularColor_freeCorePoint G side i]
    unfold regularColor
    exact if_congr ((P.deriv_heightFunction (g i)) ▸ (hs i).2) rfl rfl
  refine ⟨L,?_⟩
  have read : L.colors = List.ofFn (fun i ↦ P.signedColor G.bandColor (P.freePort side i)) := by
    apply List.ext_getElem
    · simp [L,CutContext.colors,n]
    · intro j hj hj'
      simp only [L,CutContext.colors,List.getElem_map,List.getElem_attach,List.getElem_ofFn]
      exact color _
  rw [read]
  cases side with
  | bottom => exact (congrArg List.ofFn (funext G.input_colors)).trans List.ofFn_getElem
  | top => exact (congrArg List.ofFn (funext G.output_colors)).trans List.ofFn_getElem

end StandardProjection

end Turaev94.RibbonGraphs
