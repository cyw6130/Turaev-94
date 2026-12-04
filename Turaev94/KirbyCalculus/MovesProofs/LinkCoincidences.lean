/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.DiagramIsotopySignature
import all Turaev94.KirbyCalculus.MovesProofs.CrossingVariation
import all Turaev94.KirbyCalculus.MovesProofs.CrossingPaths
import all Turaev94.KirbyCalculus.MovesProofs.PlanarIntersection
import all Turaev94.KirbyCalculus.MovesProofs.MixedCrossings

/-!
# The change of linking number at regular coincidences

For crossing computations use coordinates consisting of relative depth and
the two projected displacements. A homotopy with isolated transverse
coincidences has a signed contribution at each such point. The two endpoints
can have singular projections when using the localized path integrals.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Real Function Filter Topology MeasureTheory PlanarIntersection CrossingPaths
open scoped ContDiff

namespace FramedLinkDiagram

/-- Relative depth and picture-plane displacement of two moving curves, with
domain coordinates given by time and the respective angular parameters. -/
def homotopyDisplacement (f g : ℝ × ℝ → Space) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let p := f (x 0,x 1)
  let q := g (x 0,x 2)
  ![q.2.1-p.2.1,p.1-q.1,p.2.2-q.2.2]

private theorem smooth_homotopyDisplacement {f g : ℝ × ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (homotopyDisplacement f g) := by
  have p := hf.comp ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).prodMk (contDiff_apply ℝ _ 1))
  have q := hg.comp ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).prodMk (contDiff_apply ℝ _ 2))
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact q.snd.fst.sub p.snd.fst
  · exact p.fst.sub q.fst
  · exact p.snd.snd.sub q.snd.snd

private theorem eventually_arcIntegral_sub_eq_coincidences {f g : ℝ × ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun u ↦ f (t,u)) (2*π)) (pg : ∀ t, Periodic (fun u ↦ g (t,u)) (2*π))
    (a : ℝ) (S : Finset (Fin 3 → ℝ))
    (roots : ∀ x, x ∈ S ↔ x ∈ Icc (low a) (high a (2*π)) ∧ homotopyDisplacement f g x = 0)
    (regular : ∀ x ∈ S, x ∈ interior (Icc (low a) (high a (2*π))) ∧ (fderiv ℝ (homotopyDisplacement f g) x).det ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (fun u ↦ f (1,u)) (fun u ↦ g (1,u)) 0 (2*π) -
      arcIntegral r (fun u ↦ f (0,u)) (fun u ↦ g (0,u)) 0 (2*π) =
      (∑ x ∈ S, if 0 < (fderiv ℝ (homotopyDisplacement f g) x).det then (1:ℝ) else -1) * ∫ y, density r y := by
  let H := homotopyDisplacement f g
  have sm := smooth_homotopyDisplacement hf hg
  have per (i : Fin 2) (x) : H (x+Pi.single i.succ (2*π)) = H x := by
    fin_cases i
    · simp [H,homotopyDisplacement,show f (x 0,x 1+2*π) = _ from pf _ _]
    · simp [H,homotopyDisplacement,show g (x 0,x 2+2*π) = _ from pg _ _]
  have bound := eventually_current_sub_eq_signed_zeros a (2*π) two_pi_pos H sm per S roots regular
  let lift (t : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ := Fin.cons t x
  let lin : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi (Fin.cons 0
    (fun i : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i))
  have dl (t : ℝ) (x : Fin 2 → ℝ) : HasFDerivAt (lift t) lin x := by
    apply hasFDerivAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hasFDerivAt_const t x
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  have onAxis (i : Fin 2) : lin (Pi.single i 1) = Pi.single i.succ 1 := by
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [lin,Fin.succ_ne_zero]
    · simp [lin,Pi.single_apply,Fin.succ_inj]
  have eq (r t : ℝ) (x : Fin 2 → ℝ) : current r H (lift t x) = integrand r (fun u ↦ f (t,u)) (fun u ↦ g (t,u)) (x 0) (x 1) := by
    let P := separation (fun u ↦ f (t,u)) (fun u ↦ g (t,u))
    have st := hf.comp (contDiff_const (c := t) |>.prodMk contDiff_id)
    have su := hg.comp (contDiff_const (c := t) |>.prodMk contDiff_id)
    have det := det_separation st su x
    have d (i j : Fin 2) : fderiv ℝ (Prod.fst ∘ P) x (Pi.single j 1) i =
        part (fun y ↦ H y i.succ) j.succ (lift t x) := by
      have coord : (fun y ↦ H y i.succ) ∘ lift t = (fun v : Fin 2 → ℝ ↦ v i) ∘ Prod.fst ∘ P := by
        funext y
        fin_cases i <;> rfl
      let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
      have cf := ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i.succ).comp sm).differentiable (by simp)
      have left := (cf (lift t x)).hasFDerivAt.comp x (dl t x)
      have right := pr.hasFDerivAt.comp x ((smooth_separation st su).fst.differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt ((fun y ↦ H y i.succ) ∘ lift t) _ x at left
      rw [coord] at left
      have e := DFunLike.congr_fun (left.unique right) (Pi.single j 1)
      simp only [ContinuousLinearMap.comp_apply,onAxis] at e
      exact e.symm
    rw [det_plane] at det
    change (fderiv ℝ (Prod.fst ∘ P) x _ 0 * fderiv ℝ (Prod.fst ∘ P) x _ 1 -
      fderiv ℝ (Prod.fst ∘ P) x _ 0 * fderiv ℝ (Prod.fst ∘ P) x _ 1) = _ at det
    simp only [d] at det
    change gate r _ * density r _ * _ = _
    rw [show minor (fun y ↦ H y 1) (fun y ↦ H y 2) 1 2 (lift t x) = _ from det]
    rfl
  have eval r t : (∫ x in face a (2*π), current r H (Fin.cons t x)) =
      arcIntegral r (fun u ↦ f (t,u)) (fun u ↦ g (t,u)) 0 (2*π) := by
    change (∫ x in face a (2*π), current r H (lift t x)) = _
    simp only [eq]
    exact integral_integrand_eq_arcIntegral (hf.comp (contDiff_const.prodMk contDiff_id))
      (hg.comp (contDiff_const.prodMk contDiff_id)) (pf _) (pg _) a r
  simpa only [eval] using bound

private theorem eventually_arcIntegral_sub_eq_sum_fiber {α : Type*} [Fintype α]
    {f g : ℝ × ℝ → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun u ↦ f (t,u)) (2*π)) (pg : ∀ t, Periodic (fun u ↦ g (t,u)) (2*π))
    (p : α → Fin 3 → ℝ) (inj : Injective p)
    (inside : ∀ k, p k 0 ∈ Ioo 0 1 ∧ ∀ i : Fin 2, p k i.succ ∈ Ico 0 (2*π))
    (roots : ∀ x, x 0 ∈ Icc (0:ℝ) 1 → (∀ i : Fin 2, x i.succ ∈ Ico 0 (2*π)) →
      (f (x 0,x 1) = g (x 0,x 2) ↔ x ∈ range p))
    (regular : ∀ k, (fderiv ℝ (homotopyDisplacement f g) (p k)).det ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), arcIntegral r (fun u ↦ f (1,u)) (fun u ↦ g (1,u)) 0 (2*π) -
      arcIntegral r (fun u ↦ f (0,u)) (fun u ↦ g (0,u)) 0 (2*π) =
      (∑ k, if 0 < (fderiv ℝ (homotopyDisplacement f g) (p k)).det then (1:ℝ) else -1) * ∫ y, density r y := by
  classical
  let A := Finset.univ.image (fun k ↦ Fin.tail (p k))
  obtain ⟨b,hb,bt,bd⟩ := exists_common_cut A (by
    intro x hx i
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact (inside k).2 i)
  have bound (k) (i : Fin 2) : p k i.succ < b := bd _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)) i
  let S := Finset.univ.map (⟨p,inj⟩ : α ↪ (Fin 3 → ℝ))
  have mem (x) : x ∈ S ↔ x ∈ range p := by simp [S]
  have it (k) : p k ∈ interior (Icc (low (b-2*π)) (high (b-2*π) (2*π))) := by
    let l := low (b-2*π)
    let h := high (b-2*π) (2*π)
    let W := univ.pi (fun i ↦ Ioo (l i) (h i))
    have openW : IsOpen W := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
    apply mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (openW.mem_nhds ?_)
      (show W ⊆ Icc l h from fun y hy ↦ ⟨fun i ↦ (hy i trivial).1.le,fun i ↦ (hy i trivial).2.le⟩))
    intro i _
    exact Fin.cases (inside k).1 (fun j ↦ ⟨(sub_neg.mpr bt).trans_le ((inside k).2 j).1,
      (bound k j).trans_eq (sub_add_cancel ..).symm⟩) i
  have zero (x) : homotopyDisplacement f g x = 0 ↔ f (x 0,x 1) = g (x 0,x 2) := by
    constructor
    · intro e
      exact Prod.ext (sub_eq_zero.mp (congrFun e 1))
        (Prod.ext (sub_eq_zero.mp (congrFun e 0)).symm (sub_eq_zero.mp (congrFun e 2)))
    · intro e
      funext i
      fin_cases i <;> simp [homotopyDisplacement,e]
  have rr (x) : x ∈ S ↔ x ∈ Icc (low (b-2*π)) (high (b-2*π) (2*π)) ∧ homotopyDisplacement f g x = 0 := by
    rw [mem,zero]
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨interior_subset (it k),(roots _ (Ioo_subset_Icc_self (inside k).1) (inside k).2).mpr (mem_range_self _)⟩
    · rintro ⟨hx,e⟩
      let rep (u : ℝ) := if u < 0 then u+2*π else u
      let y : Fin 3 → ℝ := Fin.cons (x 0) (fun i ↦ rep (x i.succ))
      have hy i : y (Fin.succ i) ∈ Ico 0 (2*π) := by
        have h₀ := hx.1 i.succ
        have h₁ := hx.2 i.succ
        change b-2*π ≤ x i.succ at h₀
        change x i.succ ≤ b-2*π+2*π at h₁
        change (if _ then _ else _) ∈ _
        split_ifs <;> constructor <;> linarith
      have pull {F : ℝ × ℝ → Space} (periodic : ∀ t, Periodic (fun u ↦ F (t,u)) (2*π)) (u) :
          F (x 0,rep u) = F (x 0,u) := by unfold rep; split_ifs; exact periodic _ _; rfl
      have eq : f (y 0,y 1) = g (y 0,y 2) := (pull pf _).trans (e.trans (pull pg _).symm)
      obtain ⟨k,he⟩ := (roots y ⟨hx.1 0,hx.2 0⟩ hy).mp eq
      refine ⟨k,funext fun i ↦ Fin.cases (congrFun he 0) (fun j ↦ ?_) i⟩
      have ej : p k j.succ = rep (x j.succ) := congrFun he j.succ
      have h₀ := hx.1 j.succ
      change b-2*π ≤ x j.succ at h₀
      have low : 0 ≤ x j.succ := by
        by_contra! neg
        simp [rep,neg] at ej
        linarith [bound k j]
      simpa [rep,not_lt.mpr low] using ej
  have eq := eventually_arcIntegral_sub_eq_coincidences hf hg pf pg (b-2*π) S rr (by
    intro x hx
    obtain ⟨k,rfl⟩ := (mem x).mp hx
    exact ⟨it k,regular k⟩)
  simpa only [S,Finset.sum_map,Function.Embedding.coeFn_mk] using eq

/-- A regular coincidence contributes its oriented local multiplicity to the
change in linking number between two regular endpoint diagrams. The sign
here uses relative depth first, followed by horizontal position and height. -/
theorem linkingMatrix_sub_eq_sum_coincidences {m n : ℕ} {L : FramedLinkDiagram m} {M : FramedLinkDiagram n}
    {i j : Fin m} {k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (f g : ℝ × ℝ → Space) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun u ↦ f (t,u)) (2*π)) (pg : ∀ t, Periodic (fun u ↦ g (t,u)) (2*π))
    (f₀ : ∀ u, f (0,u) = L.curve i u) (g₀ : ∀ u, g (0,u) = L.curve j u)
    (f₁ : ∀ u, f (1,u) = M.curve k u) (g₁ : ∀ u, g (1,u) = M.curve l u)
    (a : ℝ) (S : Finset (Fin 3 → ℝ))
    (roots : ∀ x, x ∈ S ↔ x ∈ Icc (Fin.cons 0 (fun _ ↦ a)) (Fin.cons 1 (fun _ ↦ a+2*π)) ∧ homotopyDisplacement f g x = 0)
    (regular : ∀ x ∈ S, x ∈ interior (Icc (Fin.cons 0 (fun _ ↦ a)) (Fin.cons 1 (fun _ ↦ a+2*π))) ∧
      (fderiv ℝ (homotopyDisplacement f g) x).det ≠ 0) :
    L.linkingMatrix i j - M.linkingMatrix k l = ∑ x ∈ S, if 0 < (fderiv ℝ (homotopyDisplacement f g) x).det then (1:ℤ) else -1 := by
  have variation := eventually_arcIntegral_sub_eq_coincidences hf hg pf pg a S roots regular
  obtain ⟨r,eq,before,after,hr⟩ := (variation.and ((eventually_arcIntegral_eq_linkingMatrix L hij).and
    ((eventually_arcIntegral_eq_linkingMatrix M hkl).and self_mem_nhdsWithin))).exists
  rw [funext f₀,funext g₀,funext f₁,funext g₁,before,after] at eq
  have pos := (integral_density_pos (show 0 < r from hr)).ne'
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply mul_right_cancel₀ pos
  linear_combination eq

end FramedLinkDiagram
end Turaev94.KirbyCalculus
