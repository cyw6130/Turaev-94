/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.SlideParallel
public import Turaev94.KirbyCalculus.InvarianceProofs.FramedRibbonNeighborhood
import Turaev94.KirbyCalculus.InvarianceProofs.RadialMotion
import Turaev94.KirbyCalculus.InvarianceProofs.AngularCrossingSum
import all Turaev94.KirbyCalculus.InvarianceProofs.ParallelWrithe
import all Turaev94.KirbyCalculus.MovesProofs.MixedCrossings
import all Turaev94.KirbyCalculus.MovesProofs.SlideParallel

/-!
# The stationary ribbon as a collar of the actual slide annulus

The longitude field of a slide is a matrix entry of its two-component link
diagram. Interpreting that entry as a linking number of periodic space curves
identifies the framing of every pair of radial levels. The stationary collar
can therefore be straightened to the prescribed surgery strip inside any
neighborhood of the collar.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Real Set Function
open scoped ContDiff

/-- The linking number of the two parametrized space curves of a regular link
diagram is the corresponding off-diagonal entry of its linking matrix. -/
theorem FramedLinkDiagram.hasLinkingNumber_of_ne {m : ℕ} (L : FramedLinkDiagram m)
    {i j : Fin m} (ne : i ≠ j) :
    (PeriodicSpaceCurve.ofRadians (L.curve i) (L.contDiff_curve i) (L.periodic_curve i) 0).HasLinkingNumber
      (PeriodicSpaceCurve.ofRadians (L.curve j) (L.contDiff_curve j) (L.periodic_curve j) 0)
      (L.linkingMatrix i j) := by
  classical
  let B : PeriodicParallel (L.curve i) := {
    point z := (1-z.1) • L.curve i z.2 + z.1 • L.curve j z.2
    smooth := ((contDiff_const.sub contDiff_fst).smul ((L.contDiff_curve i).comp contDiff_snd)).add
      (contDiff_fst.smul ((L.contDiff_curve j).comp contDiff_snd))
    periodic d t := by simp only [L.periodic_curve i t, L.periodic_curve j t]
    central t := by simp }
  have one (t : ℝ) : B.point (1,t) = L.curve j t := by simp [B]
  let pair (v : Fin 2 → ℝ) : Real.Angle × Real.Angle := (v 0,v 1)
  let S := (L.over i j).image pair
  have occurs (v : Fin 2 → ℝ) : pair v ∈ B.overcrossings (L.periodic_curve i) 1 ↔
      L.plane i (v 0) = L.plane j (v 1) ∧ L.depth j (v 1) < L.depth i (v 0) := by
    change picture (L.curve i (v 0)) = picture (B.point (1,v 1)) ∧
      (L.curve i (v 0)).2.1 < (B.point (1,v 1)).2.1 ↔ _
    simp only [one,LinkProjection.curve,picture,Prod.mk.injEq,neg_lt_neg_iff,Complex.ext_iff]
  have area (v) : B.crossingArea (L.periodic_curve i) 1 (pair v) = L.area i j v := by
    change pictureArea (L.coreTangent i (v 0)) (deriv (picture ∘ (fun t ↦ B.point (1,t))) (v 1)) = _
    rw [funext one]
    change pictureArea (L.coreTangent i _) (L.coreTangent j _) = _
    rw [L.coreTangent_eq,L.coreTangent_eq]
    rfl
  have mem (a) : a ∈ S ↔ a ∈ B.overcrossings (L.periodic_curve i) 1 := by
    constructor
    · rintro ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      exact (occurs v).mpr ((L.mem_over i j v).mp hv).2.2
    · intro ha
      let v : Fin 2 → ℝ := ![(rep a.1).val,(rep a.2).val]
      have eq : pair v = a := Prod.ext (angle_rep _) (angle_rep _)
      exact Finset.mem_image.mpr ⟨v,(L.mem_over i j v).mpr
        ⟨(rep a.1).property,(rep a.2).property,(occurs v).mp (eq ▸ ha)⟩,eq⟩
  have inj : InjOn pair (L.over i j) := by
    intro v hv w hw eq
    obtain ⟨v₀,v₁,_⟩ := (L.mem_over i j v).mp hv
    obtain ⟨w₀,w₁,_⟩ := (L.mem_over i j w).mp hw
    have coord {x y : ℝ} (hx : x ∈ Ico 0 (2*π)) (hy : y ∈ Ico 0 (2*π))
        (e : (x : Real.Angle) = y) : x = y :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simpa using hx) (by simpa using hy)).mp e
    funext k
    fin_cases k
    · exact coord v₀ w₀ (congrArg Prod.fst eq)
    · exact coord v₁ w₁ (congrArg Prod.snd eq)
  have sum : ∑ a ∈ S, B.crossingSign (L.periodic_curve i) 1 a = L.linkingMatrix i j := by
    rw [L.linkingMatrix_eq_overcrossingSum ne,L.sum_over,Finset.sum_image inj]
    exact Finset.sum_congr rfl (fun v _ ↦ by simp only [PeriodicParallel.crossingSign,area])
  have value := B.hasLinkingNumber_of_crossings (L.contDiff_curve i) (L.periodic_curve i) 1
    (by rw [funext one]; exact L.pairwise_disjoint_range_curve ne) S mem (by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
      rw [area]
      exact L.area_ne i j hv)
  have target : PeriodicSpaceCurve.ofRadians (fun t ↦ B.point (1,t))
      (B.smooth.comp (contDiff_const.prodMk contDiff_id)) (B.periodic 1) 0 =
      PeriodicSpaceCurve.ofRadians (L.curve j) (L.contDiff_curve j) (L.periodic_curve j) 0 :=
    PeriodicSpaceCurve.ext (funext fun t ↦ one _)
  simpa only [sum,target] using value

namespace HandleSlide

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m}

private theorem ends_parallel (h : HandleSlide P Q) (i : Fin 2) :
    h.annulus.parallelCurve ⟨i.val,by fin_cases i <;> norm_num⟩ =
      PeriodicSpaceCurve.ofRadians (h.parallel.curve i) (h.parallel.contDiff_curve i)
        (h.parallel.periodic_curve i) 0 := by
  apply PeriodicSpaceCurve.ext
  funext t
  let a := h.annulus.parallelCurve ⟨(i.val : ℝ),by fin_cases i <;> norm_num⟩
  let b := PeriodicSpaceCurve.ofRadians (h.parallel.curve i) (h.parallel.contDiff_curve i)
    (h.parallel.periodic_curve i) 0
  have per : Periodic (fun u ↦ (a.point u,b.point u)) 1 := fun u ↦ Prod.ext (a.periodic u) (b.periodic u)
  obtain ⟨u,hu,e⟩ := per.exists_mem_Ico₀ zero_lt_one t
  refine (congrArg Prod.fst e).trans (Eq.trans ?_ (congrArg Prod.snd e).symm)
  change h.annulus.param (u,i.val) = h.parallel.curve i (2*π*u+0)
  rw [add_zero]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simpa only [Fin.val_zero, Nat.cast_zero] using h.inner u (Ico_subset_Icc_self hu)
  · simpa only [Fin.val_one, Nat.cast_one] using h.outer u (Ico_subset_Icc_self hu)

/-- Any two distinct ordered radial levels in the physical annulus carry
the absolute framing of the stationary surgery component. -/
theorem hasLinkingNumber_parallel_levels (h : HandleSlide P Q) {r s : Icc (0 : ℝ) 1} (ne : r ≠ s) :
    (h.annulus.parallelCurve r).HasLinkingNumber (h.annulus.parallelCurve s) (P.link.framing h.stationary) := by
  let z : Icc (0 : ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let o : Icc (0 : ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have zo : z < o := zero_lt_one (α := ℝ)
  let edge (i : Fin 2) := PeriodicSpaceCurve.ofRadians (h.parallel.curve i) (h.parallel.contDiff_curve i) (h.parallel.periodic_curve i) 0
  have zeroEnd : h.annulus.parallelCurve z = edge 0 := by
    simpa only [Fin.val_zero, Nat.cast_zero] using h.ends_parallel 0
  have oneEnd : h.annulus.parallelCurve o = edge 1 := by
    simpa only [Fin.val_one, Nat.cast_one] using h.ends_parallel 1
  rcases lt_or_gt_of_ne ne with lt | gt
  · apply ((h.annulus.linkHomotopic_parallelCurves zo lt).hasLinkingNumber_iff _).mp
    rw [zeroEnd,oneEnd,← h.longitude]
    exact h.parallel.hasLinkingNumber_of_ne (by decide)
  · apply ((h.annulus.linkHomotopic_parallelCurves zo gt).swap.hasLinkingNumber_iff _).mp
    rw [oneEnd,zeroEnd,← h.longitude,h.parallel.linkingMatrix_symm 0 1]
    exact h.parallel.hasLinkingNumber_of_ne (by decide)

/-- The entire stationary quarter-collar misses the pants, including its
boundary on the longitude. Its support lies in the original annulus. -/
theorem quarterCollar_subset_disjoint (h : HandleSlide P Q) (A : Annulus)
    (param : ∀ u, A.param u = h.annulus.param (u.1,u.2/4)) :
    range (P.link.curve h.stationary) ⊆ A.support ∧ A.support ⊆ h.annulus.support ∧ Disjoint A.support (h.pants.chart '' pantsDomain) := by
  have scale {u : ℝ} (hu : u ∈ Icc 0 1) : u/4 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have sub : A.support ⊆ h.annulus.support := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(u.1,u.2/4),⟨hu.1,scale hu.2⟩,(param u).symm⟩
  have contains : range (P.link.curve h.stationary) ⊆ A.support := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨v,hv,eq⟩ := (P.link.periodic_curve h.stationary).exists_mem_Ico₀ two_pi_pos t
    let s := v/(2*π)
    have hs : s ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hv.1 two_pi_pos.le,(div_le_one two_pi_pos).mpr hv.2.le⟩
    refine ⟨(s,0),⟨hs,le_rfl,zero_le_one⟩,?_⟩
    rw [param,zero_div,h.inner s hs,h.original,show 2*π*s = v by dsimp [s]; field_simp]
    exact eq.symm
  refine ⟨contains,sub,disjoint_left.mpr ?_⟩
  rintro x hx pants
  have outer : x ∈ range (h.parallel.curve 1) := h.pants_annulus ▸ ⟨pants,sub hx⟩
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨t,ht⟩ := outer
  let radial : Icc (0:ℝ) 1 := ⟨u.2/4,scale hu.2⟩
  let one : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have dist : radial ≠ one := by
    intro eq
    have val : u.2/4 = 1 := congrArg Subtype.val eq
    linarith [hu.2.2]
  have inRadial : A.param u ∈ range (h.annulus.parallelCurve radial).point := ⟨u.1,(param u).symm⟩
  apply disjoint_left.mp (h.annulus.disjoint_parallelCurve dist) inRadial
  have edge := congrArg (fun c : PeriodicSpaceCurve ↦ c.point (t/(2*π))) (h.ends_parallel 1)
  simp only [Annulus.parallelCurve,PeriodicSpaceCurve.ofRadians,Fin.val_one,Nat.cast_one] at edge
  rw [add_zero,show 2*π*(t/(2*π)) = t by field_simp] at edge
  exact ⟨t/(2*π),edge.trans ht⟩

/-- The stationary quarter-collar of the actual push-off annulus can be
straightened to the prescribed surgery ribbon in any neighborhood of its
support, including the angular coordinate and the framing of the full strip. -/
theorem exists_stationaryCollar_straightening (h : HandleSlide P Q) :
    ∃ A : Annulus, A.increasing = true ∧ (∀ u, A.param u = h.annulus.param (u.1,u.2/4)) ∧
      ∀ U : Set Space, IsOpen U → A.support ⊆ U →
      ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → ∃ J : SpaceIsotopy,
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, J.forward (t,x) = x) ∧
        ∀ u ∈ unitSquare, J.forward (1,A.param u) =
          P.link.ribbonStrip h.stationary (P.link.framing h.stationary - P.link.writhe h.stationary)
            (u.1,ε * (u.2-1/2)) := by
  let A := collarAnnulus h.annulus 0 true
  have param (u : ℝ × ℝ) : A.param u = h.annulus.param (u.1,u.2/4) := by
    change h.annulus.param (u.1,collarCoordinate 0 u.2) = _
    simp [collarCoordinate]
  refine ⟨A,rfl,param,fun U op sub ↦ ?_⟩
  let low : Icc (0 : ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let hi : Icc (0 : ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let mid : Icc (0 : ℝ) 1 := ⟨1/2,by norm_num⟩
  have level (r : Icc (0 : ℝ) 1) : A.parallelCurve r =
      h.annulus.parallelCurve ⟨r.val/4, by constructor <;> linarith [r.property.1,r.property.2]⟩ :=
    PeriodicSpaceCurve.ext (funext fun t ↦ param (t,r.val))
  have frame : (A.parallelCurve hi).HasLinkingNumber (A.parallelCurve low) (P.link.framing h.stationary) := by
    rw [level,level]
    apply h.hasLinkingNumber_parallel_levels
    intro eq
    have := congrArg Subtype.val eq
    norm_num [hi,low] at this
  obtain ⟨L,fix,move⟩ := A.exists_isotopy_radial_levels mid low op sub
  let ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have movesInside {x : Space} (hx : x ∈ U) : L.forward (1,x) ∈ U := by
    by_contra outside
    have eq := (show LeftInverse (fun y ↦ L.backward (1,y)) (fun y ↦ L.forward (1,y)) from
      L.left_inv 1 ht).injective (fix 1 ht _ outside)
    exact outside (eq.symm ▸ hx)
  let B := L.mapAnnulus A
  have mapped (r : Icc (0 : ℝ) 1) : (A.parallelCurve r).map L = B.parallelCurve r := rfl
  have ends := (PeriodicSpaceCurve.LinkHomotopic.map (A.disjoint_parallelCurve
    (show hi ≠ low by intro e; have := congrArg Subtype.val e; norm_num [hi,low] at this)) L).hasLinkingNumber_iff
  have linking := (ends _).mp frame
  rw [mapped,mapped] at linking
  have core (s : ℝ) : B.param (s,1/2) = P.link.curve h.stationary (2*π*s) := by
    have e := move (2*π*s)
    change L.forward (1,A.param (2*π*s/(2*π),1/2)) = A.param (2*π*s/(2*π),0) at e
    rw [show 2*π*s/(2*π) = s by field_simp] at e
    change L.forward (1,A.param (s,1/2)) = _
    rw [e,param,zero_div,← h.original]
    have endEq := congrArg (fun c : PeriodicSpaceCurve ↦ c.point s) (h.ends_parallel 0)
    simpa only [Annulus.parallelCurve,PeriodicSpaceCurve.ofRadians,Fin.val_zero,Nat.cast_zero,add_zero] using endEq
  obtain ⟨δ,pos,straight⟩ := P.link.exists_isotopy_to_framed_strip h.stationary B core linking op (by
    rintro _ ⟨u,hu,rfl⟩
    exact movesInside (sub ⟨u,hu,rfl⟩))
  refine ⟨δ,pos,fun ε he bound ↦ ?_⟩
  obtain ⟨R,fixR,act⟩ := straight ε he bound
  refine ⟨L.trans R,fun t ht x hx ↦ ?_,act⟩
  change R.forward (t,L.forward (t,x)) = x
  rw [fix t ht x hx,fixR t ht x hx]

end HandleSlide
end Turaev94.KirbyCalculus
