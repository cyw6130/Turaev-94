/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.GaussLinking
public import Turaev94.KirbyCalculus.InvarianceProofs.SphericalCrossings
public import Turaev94.RibbonGraphs.Projection
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The signed overcrossing number under a Euclidean ambient isotopy

With smaller ambient y at the overpass, an ordered mixed crossing is a
preimage of the positive y pole. Its overpass-first area has the opposite
sign to the determinant in the sphere's horizontal and vertical coordinates.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.PeriodicSpaceCurve

open RibbonGraphs Set Function Real
open scoped ContDiff

noncomputable section

private abbrev Plane := Fin 2 → ℝ

/-- The first curve passes over the second at the given pair of parameters. -/
def Overcrossing (f g : PeriodicSpaceCurve) (x : Fin 2 → ℝ) : Prop :=
  picture (f.point (x 0)) = picture (g.point (x 1)) ∧ (f.point (x 0)).2.1 < (g.point (x 1)).2.1

/-- The oriented planar area of the ordered over- and underpassing tangents. -/
def crossingArea (f g : PeriodicSpaceCurve) (x : Fin 2 → ℝ) : ℝ :=
  pictureArea (deriv (picture ∘ f.point) (x 0)) (deriv (picture ∘ g.point) (x 1))

theorem gaussMap_eq_viewingPole_iff (f g : PeriodicSpaceCurve)
    (h : Disjoint (range f.point) (range g.point)) (x : Fin 2 → ℝ) :
    f.gaussMap g h x = (0,1,0) ↔ f.Overcrossing g x := by
  let a := f.point (x 0)
  let b := g.point (x 1)
  let v := b - a
  let d := √(v.1^2 + v.2.1^2 + v.2.2^2)
  change d⁻¹ • v = _ ↔ picture a = picture b ∧ a.2.1 < b.2.1
  constructor
  · intro he
    have hy : d⁻¹ * v.2.1 = 1 := congrArg (fun p : Space ↦ p.2.1) he
    have hd : d ≠ 0 := by intro e; simp [e] at hy
    have h₁ : d⁻¹ * v.1 = 0 := congrArg Prod.fst he
    have h₂ : d⁻¹ * v.2.2 = 0 := congrArg (fun p : Space ↦ p.2.2) he
    have depth := pos_of_mul_pos_right (hy.symm ▸ zero_lt_one) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact ⟨Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (inv_ne_zero hd))).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (inv_ne_zero hd))).symm,sub_pos.mp depth⟩
  · rintro ⟨eq,lt⟩
    have h₁ : v.1 = 0 := sub_eq_zero.mpr (congrArg Prod.fst eq).symm
    have h₂ : v.2.2 = 0 := sub_eq_zero.mpr (congrArg Prod.snd eq).symm
    have pos : 0 < v.2.1 := sub_pos.mpr lt
    have len : d = v.2.1 := by simp [d,h₁,h₂,Real.sqrt_sq pos.le]
    exact Prod.ext (by change d⁻¹*v.1 = 0; rw [h₁,mul_zero])
      (Prod.ext (by change d⁻¹*v.2.1 = 1; rw [len,inv_mul_cancel₀ pos.ne'])
        (by change d⁻¹*v.2.2 = 0; rw [h₂,mul_zero]))

private theorem deriv_picture (f : PeriodicSpaceCurve) (t : ℝ) :
    deriv (picture ∘ f.point) t = picture (deriv f.point t) := by
  let L : Space →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _))
  exact (L.hasFDerivAt.comp_hasDerivAt t (f.smooth.differentiable (by simp) t).hasDerivAt).deriv

/-- At the viewing pole the planar Jacobian of the Gauss map is the negative
overpass-first crossing area divided by the square of the depth separation. -/
theorem det_pictureCoordinates_gaussMap_of_overcrossing (f g : PeriodicSpaceCurve)
    (h : Disjoint (range f.point) (range g.point)) (x : Fin 2 → ℝ) (over : f.Overcrossing g x) :
    (fderiv ℝ (pictureCoordinates ∘ f.gaussMap g h) x).det =
      -f.crossingArea g x / ((g.point (x 1)).2.1 - (f.point (x 0)).2.1)^2 := by
  let v (z : Plane) := g.point (z 1) - f.point (z 0)
  let μ (z : Plane) := (√((v z).1^2 + (v z).2.1^2 + (v z).2.2^2))⁻¹
  have dv := (((g.smooth.differentiable (by simp) (x 1)).hasDerivAt.hasFDerivAt).comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).sub
    (((f.smooth.differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt)
  have da : (v x).1 = 0 := sub_eq_zero.mpr (congrArg Prod.fst over.1).symm
  have db : (v x).2.2 = 0 := sub_eq_zero.mpr (congrArg Prod.snd over.1).symm
  have pos : 0 < (v x).2.1 := sub_pos.mpr over.2
  have len : √((v x).1^2 + (v x).2.1^2 + (v x).2.2^2) = (v x).2.1 := by simp [da,db,Real.sqrt_sq pos.le]
  have hv : DifferentiableAt ℝ v x := dv.differentiableAt
  have hu : DifferentiableAt ℝ μ x := by
    have sq := ((hv.fst.pow 2).add (hv.snd.fst.pow 2)).add (hv.snd.snd.pow 2)
    have nz : (v x).1^2 + (v x).2.1^2 + (v x).2.2^2 ≠ 0 := by simp [da,db,pos.ne']
    exact (sq.sqrt nz).inv (len.trans_ne pos.ne')
  have dz : pictureCoordinates (v x) = 0 := by funext j; fin_cases j <;> assumption
  have d := (hu.hasFDerivAt.smul (pictureCoordinates.hasFDerivAt.comp x dv))
  have repr : pictureCoordinates ∘ f.gaussMap g h = fun z ↦ μ z • pictureCoordinates (v z) :=
    funext fun z ↦ map_smul pictureCoordinates (μ z) (v z)
  change HasFDerivAt (fun z ↦ μ z • pictureCoordinates (v z))
    (μ x • _ + (fderiv ℝ μ x).smulRight (pictureCoordinates (v x))) x at d
  rw [dz] at d
  rw [repr,d.fderiv]
  rw [crossingArea,deriv_picture,deriv_picture]
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),LinearMap.toMatrix_eq_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  have hm : μ x = ((v x).2.1)⁻¹ := congrArg Inv.inv len
  simp [hm,v,pictureCoordinates,picture,pictureArea,div_eq_mul_inv,← inv_pow]
  ring

/-- The finite set of transverse mixed overcrossings on one unit square.
The cut in either angular variable avoids the crossings. -/
structure RegularOvercrossings (f g : PeriodicSpaceCurve) (S : Finset (Fin 2 → ℝ)) : Prop where
  mem_iff : ∀ x, x ∈ S ↔ x ∈ Icc 0 1 ∧ f.Overcrossing g x
  interior : ∀ x ∈ S, x ∈ interior (Icc (0 : Fin 2 → ℝ) 1)
  transverse : ∀ x ∈ S, f.crossingArea g x ≠ 0

private theorem regularPoleFiber {f g : PeriodicSpaceCurve}
    (sep : Disjoint (range f.point) (range g.point)) {S : Finset Plane} (h : f.RegularOvercrossings g S) :
    RegularPoleFiber (f.gaussMap g sep) S where
  mem_iff x := by rw [gaussMap_eq_viewingPole_iff,h.mem_iff]
  interior := h.interior
  regular x hx := by
    have over := ((h.mem_iff x).mp hx).2
    rw [det_pictureCoordinates_gaussMap_of_overcrossing _ _ sep _ over]
    exact div_ne_zero (neg_ne_zero.mpr (h.transverse x hx)) (pow_ne_zero _ (sub_pos.mpr over.2).ne')

private theorem sum_pole {f g : PeriodicSpaceCurve}
    (sep : Disjoint (range f.point) (range g.point)) {S : Finset Plane} (h : f.RegularOvercrossings g S) :
    (∑ x ∈ S, if 0 < (fderiv ℝ (pictureCoordinates ∘ f.gaussMap g sep) x).det then (1 : ℤ) else -1) =
      -(∑ x ∈ S, if 0 < f.crossingArea g x then 1 else -1) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have over := ((h.mem_iff x).mp hx).2
  rw [det_pictureCoordinates_gaussMap_of_overcrossing _ _ sep _ over]
  have pos := sq_pos_of_pos (sub_pos.mpr over.2)
  rcases (h.transverse x hx).lt_or_gt with hn | hp
  · simp [hn.not_gt,div_pos (neg_pos.mpr hn) pos]
  · simp [hp,(div_neg_of_neg_of_pos (neg_neg_of_pos hp) pos).not_gt]

/-- The mixed overcrossing sum is invariant under a smooth deformation of two
disjoint periodic curves. Crossings need only be regular at the two endpoints. -/
theorem signed_overcrossing_sum_eq_of_homotopy (f g : ℝ × ℝ → Space)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (pf : ∀ t, Periodic (fun s ↦ f (t,s)) 1) (pg : ∀ t, Periodic (fun s ↦ g (t,s)) 1)
    (sep : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (range fun s ↦ f (t,s)) (range fun s ↦ g (t,s)))
    {S₀ S₁ : Finset (Fin 2 → ℝ)}
    (h₀ : (slice f hf pf 0).RegularOvercrossings (slice g hg pg 0) S₀)
    (h₁ : (slice f hf pf 1).RegularOvercrossings (slice g hg pg 1) S₁) :
    (∑ x ∈ S₁, if 0 < (slice f hf pf 1).crossingArea (slice g hg pg 1) x then (1 : ℤ) else -1) =
      ∑ x ∈ S₀, if 0 < (slice f hf pf 0).crossingArea (slice g hg pg 0) x then 1 else -1 := by
  obtain ⟨q,hq,unit,period,first,last⟩ := exists_gaussMap_homotopy f g hf hg pf pg sep
  have H := (regularPoleFiber (sep 0 ⟨le_rfl,zero_le_one⟩) h₀).signed_sum_eq_of_homotopy
    (regularPoleFiber (sep 1 ⟨zero_le_one,le_rfl⟩) h₁) q hq unit period first last
  exact neg_inj.mp ((sum_pole (sep 1 ⟨zero_le_one,le_rfl⟩) h₁).symm.trans
    (H.trans (sum_pole (sep 0 ⟨le_rfl,zero_le_one⟩) h₀)))

/-- A Euclidean ambient isotopy preserves the signed count of crossings of the
first component over the second in regular endpoint projections. -/
theorem signed_overcrossing_sum_map (f g : PeriodicSpaceCurve)
    (h : Disjoint (range f.point) (range g.point)) (J : SpaceIsotopy)
    {S T : Finset (Fin 2 → ℝ)}
    (hS : f.RegularOvercrossings g S) (hT : (f.map J).RegularOvercrossings (g.map J) T) :
    (∑ x ∈ T, if 0 < (f.map J).crossingArea (g.map J) x then (1 : ℤ) else -1) =
      ∑ x ∈ S, if 0 < f.crossingArea g x then 1 else -1 := by
  let moved (c : PeriodicSpaceCurve) (z : ℝ × ℝ) := J.forward (z.1,c.point z.2)
  have smooth (c) : ContDiff ℝ ∞ (moved c) :=
    J.smooth.comp (contDiff_fst.prodMk (c.smooth.comp contDiff_snd))
  have period (c : PeriodicSpaceCurve) (t : ℝ) : Periodic (fun u ↦ moved c (t,u)) 1 :=
    fun s ↦ congrArg (fun v ↦ J.forward (t,v)) (c.periodic s)
  have initial (c) : slice (moved c) (smooth c) (period c) 0 = c :=
    PeriodicSpaceCurve.ext (funext fun s ↦ J.start (c.point s))
  have final (c) : slice (moved c) (smooth c) (period c) 1 = c.map J := rfl
  have sep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Disjoint (range fun s ↦ moved f (t,s)) (range fun s ↦ moved g (t,s)) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨u,he⟩
    have inv : LeftInverse (fun p ↦ J.backward (t,p)) (fun p ↦ J.forward (t,p)) := J.left_inv t ht
    exact disjoint_left.mp h (mem_range_self s) ⟨u,inv.injective he⟩
  rw [← initial f,← initial g] at hS
  rw [← final f,← final g] at hT
  simpa only [initial,final] using signed_overcrossing_sum_eq_of_homotopy _ _ (smooth f) (smooth g) (period f) (period g) sep hS hT


end
end Turaev94.KirbyCalculus.PeriodicSpaceCurve
