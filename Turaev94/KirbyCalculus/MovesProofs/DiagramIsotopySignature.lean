/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Turaev94.KirbyCalculus.MovesProofs.CrossingHomotopy
import all Turaev94.KirbyCalculus.MovesProofs.MixedCrossings
import Turaev94.KirbyCalculus.MovesProofs.Signature

/-!
# The surgery signature along ambient isotopies

Apply conservation of planar crossing counts to two distinct spatial cores.
The angular lift at the endpoint deforms to the identity on each component.
The mixed entries persist throughout this comparison, while the absolute
framings are part of the isotopy data.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open Set Function Real RibbonGraphs CategoryTheory
open scoped ContDiff

private abbrev Square := Fin 2 → ℝ

namespace FramedLinkDiagram

private def spatialDifference (u v : Space) : Square × ℝ :=
  (![u.1-v.1,u.2.2-v.2.2],v.2.1-u.2.1)

private theorem spatialDifference_ne {u v : Space} (h : u ≠ v) : spatialDifference u v ≠ 0 := by
  intro e
  apply h
  refine Prod.ext (sub_eq_zero.mp (congrArg (fun (z : Square × ℝ) ↦ z.1 0) e))
    (Prod.ext (sub_eq_zero.mp (congrArg Prod.snd e)).symm (sub_eq_zero.mp (congrArg (fun (z : Square × ℝ) ↦ z.1 1) e)))

private theorem smooth_spatialDifference : ContDiff ℝ ∞ (Function.uncurry spatialDifference) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.fst.sub contDiff_snd.fst
    · exact contDiff_fst.snd.snd.sub contDiff_snd.snd.snd
  · exact contDiff_snd.snd.fst.sub contDiff_fst.snd.fst

private def difference {m : ℕ} (L : FramedLinkDiagram m) (i j : Fin m) (x : Square) : Square × ℝ :=
  spatialDifference (L.curve i (x 0)) (L.curve j (x 1))

private theorem difference_fst {m : ℕ} (L : FramedLinkDiagram m) (i j : Fin m) :
    Prod.fst ∘ difference L i j = displacement L i j := rfl

private theorem difference_periodic {m : ℕ} (L : FramedLinkDiagram m) (i j : Fin m) (k : Fin 2) (x : Square) :
    difference L i j (x + Pi.single k period) = difference L i j x := by
  fin_cases k
  · simp [difference,show L.curve i (x 0 + period) = _ from L.periodic_curve i _]
  · simp [difference,show L.curve j (x 1 + period) = _ from L.periodic_curve j _]

private theorem regular_over {m : ℕ} (L : FramedLinkDiagram m) {i j : Fin m} (hij : i ≠ j)
    {b : ℝ} (bp : 0 < b) (hb : b < period) (bound : ∀ x ∈ over L i j, ∀ k, x k < b) :
    let p := difference L i j
    let K := Icc (fun _ : Fin 2 ↦ b-period) (fun _ ↦ b-period+period)
    (∀ x, x ∈ over L i j ↔ x ∈ K ∧ 0 ≤ (p x).2 ∧ (p x).1 = 0) ∧
      ∀ x ∈ over L i j, x ∈ interior K ∧ 0 < (p x).2 ∧ (fderiv ℝ (Prod.fst ∘ p) x).det ≠ 0 := by
  let p := difference L i j
  have members (x : Square) : x ∈ over L i j ↔ x 0 ∈ Ico 0 period ∧ x 1 ∈ Ico 0 period ∧
      0 ≤ (p x).2 ∧ (p x).1 = 0 := by
    rw [mem_over]
    have zero : (p x).1 = 0 ↔ L.plane i (x 0) = L.plane j (x 1) := by
      constructor
      · exact fun h ↦ Complex.ext (sub_eq_zero.mp (congrFun h 0)) (sub_eq_zero.mp (congrFun h 1))
      · intro h
        change displacement L i j x = 0
        ext k
        fin_cases k <;> simp [displacement,h]
    rw [zero]
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ 0 ≤ -L.depth j (x 1) - -L.depth i (x 0) ∧ _)
    refine and_congr_right fun ht ↦ and_congr_right fun hu ↦ ⟨fun ⟨he,hd⟩ ↦ ⟨by linarith,he⟩,?_⟩
    rintro ⟨hd,he⟩
    refine ⟨he,lt_of_le_of_ne (by linarith) (fun e ↦ hij ?_)⟩
    apply congrArg Prod.fst (L.embedded (a₁ := (i,⟨x 0,ht⟩)) (a₂ := (j,⟨x 1,hu⟩)) _)
    exact Prod.ext (congrArg Complex.re he) (Prod.ext (congrArg Neg.neg e.symm) (congrArg Complex.im he))
  obtain ⟨roots,inside⟩ := fiber_on_cut (over L i j) _ members
    (fun k x h ↦ by change 0 ≤ (difference L i j _).2 ∧ (difference L i j _).1 = 0; rwa [difference_periodic]) b bp hb bound
  refine ⟨roots,fun x hx ↦ ⟨inside _ hx,?_,?_⟩⟩
  · have d := ((mem_over L i j x).mp hx).2.2.2
    change 0 < -L.depth j (x 1) - -L.depth i (x 0)
    linarith
  · rw [difference_fst,det_displacement]
    exact neg_ne_zero.mpr (area_ne L i j hx)

private theorem sum_sign_det_difference {m : ℕ} (L : FramedLinkDiagram m) (i j : Fin m) :
    (∑ x ∈ over L i j, if 0 < (fderiv ℝ (Prod.fst ∘ difference L i j) x).det then (1 : ℤ) else -1) =
      -L.overcrossingSum i j := by
  rw [sum_over,← Finset.sum_neg_distrib,difference_fst]
  apply Finset.sum_congr rfl
  intro x hx
  rw [det_displacement]
  rcases (area_ne L i j hx).lt_or_gt with h | h <;> simp [h,h.not_gt]

/-- Two disjoint families of periodic curves preserve their directed crossing
count between regular endpoint diagrams. Their intermediate projections may
have tangencies, higher multiple points, or infinitely many crossings. -/
theorem overcrossingSum_eq_of_homotopy {m n : ℕ} {L : FramedLinkDiagram m} {M : FramedLinkDiagram n}
    {i j : Fin m} {k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (f g : ℝ × ℝ → Space) (cf : Continuous f) (cg : Continuous g)
    (sf : ∀ t, ContDiff ℝ ∞ (fun u ↦ f (t,u))) (sg : ∀ t, ContDiff ℝ ∞ (fun u ↦ g (t,u)))
    (pf : ∀ t, Periodic (fun u ↦ f (t,u)) (2*π)) (pg : ∀ t, Periodic (fun u ↦ g (t,u)) (2*π))
    (apart : ∀ t ∈ Icc (0:ℝ) 1, ∀ u v, f (t,u) ≠ g (t,v))
    (f₀ : ∀ u, f (0,u) = L.curve i u) (g₀ : ∀ u, g (0,u) = L.curve j u)
    (f₁ : ∀ u, f (1,u) = M.curve k u) (g₁ : ∀ u, g (1,u) = M.curve l u) :
    L.overcrossingSum i j = M.overcrossingSum k l := by
  classical
  let H (p : ℝ × Square) := spatialDifference (f (p.1,p.2 0)) (g (p.1,p.2 1))
  have cont : Continuous H := smooth_spatialDifference.continuous.comp
    ((cf.comp (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))).prodMk
      (cg.comp (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd))))
  have smooth (t : ℝ) : ContDiff ℝ ∞ (fun x ↦ H (t,x)) := smooth_spatialDifference.comp
    (((sf t).comp (contDiff_apply ℝ _ 0)).prodMk ((sg t).comp (contDiff_apply ℝ _ 1)))
  have periodic (t) (d : Fin 2) (x : Square) : H (t,x+Pi.single d period) = H (t,x) := by
    fin_cases d
    · simp [H,show f (t,x 0+period) = _ from pf t (x 0)]
    · simp [H,show g (t,x 1+period) = _ from pg t (x 1)]
  have first : (fun x ↦ H (0,x)) = difference L i j := funext fun x ↦ congrArg₂ spatialDifference (f₀ _) (g₀ _)
  have last : (fun x ↦ H (1,x)) = difference M k l := funext fun x ↦ congrArg₂ spatialDifference (f₁ _) (g₁ _)
  have bounded {d} (A : FramedLinkDiagram d) (u v : Fin d) {x} (hx : x ∈ over A u v) (idx : Fin 2) :
      x idx ∈ Ico 0 period := by
    fin_cases idx
    · exact ((mem_over A u v x).mp hx).1
    · exact ((mem_over A u v x).mp hx).2.1
  obtain ⟨b,bp,hb,bound⟩ := exists_common_cut (over L i j ∪ over M k l) (by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (bounded L i j) (bounded M k l))
  obtain ⟨r₀,s₀⟩ := regular_over L hij bp hb (fun x hx ↦ bound x (Finset.mem_union_left _ hx))
  obtain ⟨r₁,s₁⟩ := regular_over M hkl bp hb (fun x hx ↦ bound x (Finset.mem_union_right _ hx))
  have result := PlanarIntersection.sum_sign_det_eq_of_homotopy (b-period) period two_pi_pos H cont smooth periodic
    (fun t ht x _ ↦ spatialDifference_ne (apart t ht _ _)) (over L i j) (over M k l)
    (by simpa only [congrFun first] using r₀) (by simpa only [congrFun last] using r₁)
    (by simpa only [congrFun first,Function.comp_def] using s₀) (by simpa only [congrFun last,Function.comp_def] using s₁)
  change (∑ x ∈ _, if 0 < (fderiv ℝ (Prod.fst ∘ (fun y ↦ H (0,y))) x).det then (1:ℤ) else -1) =
    ∑ x ∈ _, if 0 < (fderiv ℝ (Prod.fst ∘ (fun y ↦ H (1,y))) x).det then 1 else -1 at result
  simpa only [first,last,sum_sign_det_difference,neg_inj] using result

end FramedLinkDiagram

namespace DiagramIsotopy

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P Q : SurgeryPair C m} (J : DiagramIsotopy P Q)

private noncomputable def path (i : Fin m) (z : ℝ × ℝ) : Space :=
  if z.1 ≤ 1/2 then J.ambient.forward (2*z.1,P.link.curve i z.2)
  else Q.link.curve (J.components i) ((2-2*z.1)*(J.reparam i).angle z.2+(2*z.1-1)*z.2)

private theorem continuous_path (i : Fin m) : Continuous (path J i) := by
  apply Continuous.if_le _ _ continuous_fst continuous_const
  · intro z hz
    norm_num [hz]
    exact (J.curves_eq i z.2).symm
  · exact J.ambient.smooth.continuous.comp ((continuous_const.mul continuous_fst).prodMk
      ((P.link.contDiff_curve i).continuous.comp continuous_snd))
  · apply (Q.link.contDiff_curve _).continuous.comp
    exact ((continuous_const.sub (continuous_const.mul continuous_fst)).mul
      ((J.reparam i).smooth.continuous.comp continuous_snd)).add
      (((continuous_const.mul continuous_fst).sub continuous_const).mul continuous_snd)


private theorem smooth_path (i : Fin m) (t : ℝ) : ContDiff ℝ ∞ (fun u ↦ path J i (t,u)) := by
  by_cases ht : t ≤ 1/2
  · simpa only [path,ht,↓reduceIte,Function.comp_def] using J.ambient.smooth.comp (contDiff_const (c := 2*t) |>.prodMk (P.link.contDiff_curve i))
  · simp only [path,ht,↓reduceIte]
    exact (Q.link.contDiff_curve _).comp ((contDiff_const.mul (J.reparam i).smooth).add (contDiff_const.mul contDiff_id))

private theorem periodic_path (i : Fin m) (t : ℝ) : Periodic (fun u ↦ path J i (t,u)) (2*π) := by
  intro u
  simp only [path]
  split_ifs
  · rw [P.link.periodic_curve i u]
  · rw [(J.reparam i).degree_one,show (2-2*t)*((J.reparam i).angle u + 2*π)+(2*t-1)*(u+2*π) =
      ((2-2*t)*(J.reparam i).angle u+(2*t-1)*u)+2*π by ring,Q.link.periodic_curve _ _]

/-- A diagram isotopy transports every entry of the linking matrix by its
component permutation, even when the intermediate drawings are singular. -/
theorem linkingMatrix_eq (i j : Fin m) :
    P.link.linkingMatrix i j = Q.link.linkingMatrix (J.components i) (J.components j) := by
  by_cases h : i = j
  · subst j
    simpa using (J.framings_eq i).symm
  have h' := J.components.injective.ne h
  rw [P.link.linkingMatrix_eq_overcrossingSum h,Q.link.linkingMatrix_eq_overcrossingSum h']
  apply FramedLinkDiagram.overcrossingSum_eq_of_homotopy h h' (path J i) (path J j)
    (continuous_path J i) (continuous_path J j) (smooth_path J i) (smooth_path J j)
    (periodic_path J i) (periodic_path J j)
  · intro t ht u v
    simp only [path]
    split_ifs with e
    · have ht' : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
      have inj : Injective (fun p ↦ J.ambient.forward (2*t,p)) := (show LeftInverse
        (fun p ↦ J.ambient.backward (2*t,p)) _ from J.ambient.left_inv _ ht').injective
      exact inj.ne (fun eq ↦ disjoint_left.mp (P.link.pairwise_disjoint_range_curve h)
        (mem_range_self u) ⟨v,eq.symm⟩)
    · exact fun eq ↦ disjoint_left.mp (Q.link.pairwise_disjoint_range_curve h') (mem_range_self _) ⟨_,eq.symm⟩
  all_goals norm_num [path,J.ambient.start]

include J in
/-- The absolute framings and directed mixed crossing sums give the same
inertia before and after a diagram isotopy. -/
theorem signature_eq : P.link.signature = Q.link.signature := by
  apply P.link.signature_eq_of_reindexed_congruence Q.link J.components 1 isUnit_one
  rw [Matrix.transpose_one,one_mul,mul_one]
  ext i j
  exact congrArg (fun n : ℤ ↦ (n : ℝ)) (J.linkingMatrix_eq i j).symm

end DiagramIsotopy
end Turaev94.KirbyCalculus
