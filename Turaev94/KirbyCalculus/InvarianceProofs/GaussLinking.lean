/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
public import Turaev94.KirbyCalculus.InvarianceProofs.GaussFlux
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Gauss integral of two disjoint closed curves

Use turns on each parameter circle. The direction from the first curve to the
second gives the numerator det(f − g, f′, g′) in the usual Gauss formula.
The norm in that formula is Euclidean, even though the ambient coordinate
product in the geometry API carries the maximum norm.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Set Function Real
open scoped ContDiff

noncomputable section

/-- A smooth closed spatial curve parametrized in turns. -/
@[ext]
structure PeriodicSpaceCurve where
  point : ℝ → Space
  smooth : ContDiff ℝ ∞ point
  periodic : Periodic point 1

namespace PeriodicSpaceCurve

private def squaredLength (v : Space) : ℝ := v.1^2 + v.2.1^2 + v.2.2^2

private theorem squaredLength_pos {v : Space} (h : v ≠ 0) : 0 < squaredLength v := by
  by_contra! he
  unfold squaredLength at he
  apply h
  ext <;> dsimp <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]

private def unitDirection (v : Space) : Space := (√(squaredLength v))⁻¹ • v

private theorem squaredLength_unitDirection {v : Space} (h : v ≠ 0) :
    squaredLength (unitDirection v) = 1 := by
  have hpos := squaredLength_pos h
  have hlen := Real.sq_sqrt hpos.le
  simp only [unitDirection,squaredLength,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow]
  rw [← mul_add, ← mul_add]
  change (√(squaredLength v))⁻¹ ^ 2 * squaredLength v = 1
  rw [inv_pow,hlen,inv_mul_cancel₀ hpos.ne']

private theorem smooth_unitDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Space} (h : ContDiff ℝ ∞ f) (hn : ∀ x, f x ≠ 0) :
    ContDiff ℝ ∞ (unitDirection ∘ f) := by
  have hs : ContDiff ℝ ∞ (fun x ↦ squaredLength (f x)) :=
    ((h.fst.pow 2).add (h.snd.fst.pow 2)).add (h.snd.snd.pow 2)
  have pos (x) := squaredLength_pos (hn x)
  exact ((hs.sqrt (fun x ↦ (pos x).ne')).inv (fun x ↦ (Real.sqrt_pos.mpr (pos x)).ne')).smul h

/-- The point on the Euclidean unit sphere directed from the first curve to the second. -/
def gaussMap (f g : PeriodicSpaceCurve) (_h : Disjoint (range f.point) (range g.point))
    (x : Fin 2 → ℝ) : Space :=
  let v := g.point (x 1) - f.point (x 0)
  (√(v.1^2 + v.2.1^2 + v.2.2^2))⁻¹ • v

private theorem gaussMap_eq (f g : PeriodicSpaceCurve) (h : Disjoint (range f.point) (range g.point)) :
    gaussMap f g h = fun x ↦ unitDirection (g.point (x 1) - f.point (x 0)) := rfl

theorem gaussMap_unit (f g : PeriodicSpaceCurve) (h : Disjoint (range f.point) (range g.point))
    (x : Fin 2 → ℝ) : let v := gaussMap f g h x
      v.1^2 + v.2.1^2 + v.2.2^2 = 1 :=
  squaredLength_unitDirection fun he ↦ disjoint_left.mp h (mem_range_self (x 0))
    ⟨x 1, sub_eq_zero.mp he⟩

theorem contDiff_gaussMap (f g : PeriodicSpaceCurve) (h : Disjoint (range f.point) (range g.point)) :
    ContDiff ℝ ∞ (gaussMap f g h) :=
  smooth_unitDirection ((g.smooth.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).sub
    (f.smooth.comp (contDiff_apply ℝ _ 0))) fun x he ↦
      disjoint_left.mp h (mem_range_self (x 0)) ⟨x 1, sub_eq_zero.mp he⟩

/-- The Gauss linking integral for a pair of disjoint curves, with total
area of the unit sphere normalized to one. -/
def gaussLinkingIntegral (f g : PeriodicSpaceCurve) (h : Disjoint (range f.point) (range g.point)) :
    ℝ := sphericalAreaIntegral (gaussMap f g h) / (4 * π)

/-- The time slice of a parametrized family of periodic curves. -/
def slice (f : ℝ × ℝ → Space) (hf : ContDiff ℝ ∞ f)
    (period : ∀ t, Periodic (fun s ↦ f (t,s)) 1) (t : ℝ) : PeriodicSpaceCurve :=
  ⟨fun s ↦ f (t,s), hf.comp (contDiff_const.prodMk contDiff_id), period t⟩

/-- A smooth deformation of disjoint curves induces a periodic homotopy of
their Gauss maps, constant beyond the two end times. -/
theorem exists_gaussMap_homotopy (f g : ℝ × ℝ → Space)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun s ↦ f (t,s)) 1) (pg : ∀ t, Periodic (fun s ↦ g (t,s)) 1)
    (sep : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (range fun s ↦ f (t,s)) (range fun s ↦ g (t,s))) :
    ∃ q : (Fin 3 → ℝ) → Space, ContDiff ℝ ∞ q ∧
      (∀ x, (q x).1^2 + (q x).2.1^2 + (q x).2.2^2 = 1) ∧
      (∀ (i : Fin 2) x, q (x + Pi.single i.succ 1) = q x) ∧
      q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (0 : ℝ) =
        (slice f hf pf 0).gaussMap (slice g hg pg 0) (sep 0 ⟨le_rfl,zero_le_one⟩) ∧
      q ∘ Fin.cons (α := fun _ : Fin 3 ↦ ℝ) (1 : ℝ) =
        (slice f hf pf 1).gaussMap (slice g hg pg 1) (sep 1 ⟨zero_le_one,le_rfl⟩) := by
  let time (x : Fin 3 → ℝ) := smoothTransition (x 0)
  let diff (x : Fin 3 → ℝ) := g (time x,x 2) - f (time x,x 1)
  let q := unitDirection ∘ diff
  have proj (i : Fin 3) : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ x i) := contDiff_apply ℝ _ i
  have ht : ContDiff ℝ ∞ time := smoothTransition.contDiff.comp (proj 0)
  have hd : ContDiff ℝ ∞ diff :=
    (hg.comp (ht.prodMk (proj 2))).sub (hf.comp (ht.prodMk (proj 1)))
  have hn (x) : diff x ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    have ht' : time x ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
    exact disjoint_left.mp (sep _ ht') (mem_range_self (x 1)) ⟨x 2,eq⟩
  have unit (x) := squaredLength_unitDirection (hn x)
  have period (i : Fin 2) (x : Fin 3 → ℝ) : q (x + Pi.single i.succ 1) = q x := by
    fin_cases i <;> simp [q,diff,time,pf _ _,pg _ _]
  have face (t : ℝ) (x : Fin 2 → ℝ) :
      q (Fin.cons (α := fun _ : Fin 3 ↦ ℝ) t x) =
        unitDirection (g (smoothTransition t,x 1) - f (smoothTransition t,x 0)) := rfl
  refine ⟨q,smooth_unitDirection hd hn,unit,period,?_,?_⟩ <;>
    funext x <;> simp only [comp_apply,face,gaussMap_eq,slice,smoothTransition.one,smoothTransition.zero]

/-- Invariance under a smooth deformation in which the two component images
stay disjoint. A single component may pass through self-intersections. -/
theorem gaussLinkingIntegral_eq_of_homotopy (f g : ℝ × ℝ → Space)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun s ↦ f (t,s)) 1) (pg : ∀ t, Periodic (fun s ↦ g (t,s)) 1)
    (sep : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (range fun s ↦ f (t,s)) (range fun s ↦ g (t,s))) :
    (slice f hf pf 1).gaussLinkingIntegral (slice g hg pg 1) (sep 1 ⟨zero_le_one,le_rfl⟩) =
    (slice f hf pf 0).gaussLinkingIntegral (slice g hg pg 0) (sep 0 ⟨le_rfl,zero_le_one⟩) := by
  obtain ⟨q,hq,unit,period,h₀,h₁⟩ := exists_gaussMap_homotopy f g hf hg pf pg sep
  have eq := sphericalAreaIntegral_eq_of_homotopy q hq unit period
  rw [h₀,h₁] at eq
  exact congrArg (· / (4*π)) eq

/-- Transport a parametrized closed curve by a Euclidean ambient isotopy. -/
def map (f : PeriodicSpaceCurve) (J : SpaceIsotopy) : PeriodicSpaceCurve where
  point s := J.forward (1,f.point s)
  smooth := J.smooth.comp (contDiff_const.prodMk f.smooth)
  periodic s := congrArg (fun p ↦ J.forward (1,p)) (f.periodic s)

theorem disjoint_map {f g : PeriodicSpaceCurve} (h : Disjoint (range f.point) (range g.point))
    (J : SpaceIsotopy) : Disjoint (range (f.map J).point) (range (g.map J).point) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,he⟩
  have inj : Injective (fun p ↦ J.forward (1,p)) := (show LeftInverse (fun p ↦ J.backward (1,p)) _ from J.left_inv 1 ⟨zero_le_one,le_rfl⟩).injective
  exact disjoint_left.mp h (mem_range_self _) ⟨t,inj he⟩

/-- A single ambient isotopy preserves the Gauss linking integral, even if the
intermediate planar diagrams have nonregular crossings. -/
theorem gaussLinkingIntegral_map (f g : PeriodicSpaceCurve) (h : Disjoint (range f.point) (range g.point))
    (J : SpaceIsotopy) :
    (f.map J).gaussLinkingIntegral (g.map J) (disjoint_map h J) = f.gaussLinkingIntegral g h := by
  let moved (c : PeriodicSpaceCurve) (u : ℝ × ℝ) := J.forward (u.1,c.point u.2)
  have smooth (c) : ContDiff ℝ ∞ (moved c) := J.smooth.comp (contDiff_fst.prodMk (c.smooth.comp contDiff_snd))
  have period (c : PeriodicSpaceCurve) (t : ℝ) : Periodic (fun s ↦ moved c (t,s)) 1 :=
    fun s ↦ congrArg (fun p ↦ J.forward (t,p)) (c.periodic s)
  have sep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Disjoint (range fun s ↦ moved f (t,s)) (range fun s ↦ moved g (t,s)) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨u,he⟩
    have inj : Injective (fun p ↦ J.forward (t,p)) := (show LeftInverse (fun p ↦ J.backward (t,p)) _ from J.left_inv t ht).injective
    exact disjoint_left.mp h (mem_range_self _) ⟨u,inj he⟩
  have eq := gaussLinkingIntegral_eq_of_homotopy _ _ (smooth f) (smooth g) (period f) (period g) sep
  change (sphericalAreaIntegral (fun x ↦ unitDirection
    (J.forward (1,g.point (x 1)) - J.forward (1,f.point (x 0)))) / (4*π)) = _
  simpa only [gaussLinkingIntegral,gaussMap_eq,slice,moved,J.start] using eq

end PeriodicSpaceCurve
end
end Turaev94.KirbyCalculus
