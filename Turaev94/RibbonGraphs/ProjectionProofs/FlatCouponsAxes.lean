/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Surface
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Aligning the two oriented axes of a coupon

Three coordinate-plane rotations put the first tangent on the positive horizontal
axis and the second tangent into the picture plane with positive height. A final
shear removes its horizontal component. All four operations start at the identity.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Coupon

open Function
open scoped ContDiff

private noncomputable def rot (θ x y : ℝ) :=
  (Real.cos θ*x + Real.sin θ*y, Real.cos θ*y - Real.sin θ*x)

private theorem rot_zero (x y : ℝ) : rot 0 x y = (x,y) := by simp [rot]

private theorem rot_injective (θ : ℝ) : Injective (fun p : ℝ × ℝ ↦ rot θ p.1 p.2) := by
  rintro ⟨x,y⟩ ⟨X,Y⟩ h
  obtain ⟨a,b⟩ := Prod.mk.inj (show rot θ x y = rot θ X Y from h)
  have tr := Real.sin_sq_add_cos_sq θ
  apply Prod.ext
  · linear_combination Real.cos θ * a - Real.sin θ * b + (X-x) * tr
  · linear_combination Real.sin θ * a + Real.cos θ * b + (Y-y) * tr

private theorem exists_rot (x y : ℝ) : ∃ θ r : ℝ, 0 ≤ r ∧ rot θ x y = (r,0) := by
  let z : ℂ := ⟨x,y⟩
  have cx : ‖z‖ * Real.cos z.arg = x := Complex.norm_mul_cos_arg z
  have sy : ‖z‖ * Real.sin z.arg = y := Complex.norm_mul_sin_arg z
  refine ⟨z.arg,‖z‖,norm_nonneg _,Prod.ext ?_ ?_⟩
  · change Real.cos z.arg * x + Real.sin z.arg * y = ‖z‖
    linear_combination ‖z‖ * Real.sin_sq_add_cos_sq z.arg - Real.cos z.arg * cx - Real.sin z.arg * sy
  · change Real.cos z.arg * y - Real.sin z.arg * x = 0
    linear_combination Real.sin z.arg * cx - Real.cos z.arg * sy

private noncomputable def xy (θ : ℝ) (w : Space) : Space :=
  ((rot θ w.1 w.2.1).1,(rot θ w.1 w.2.1).2,w.2.2)

private noncomputable def xz (θ : ℝ) (w : Space) : Space :=
  ((rot θ w.1 w.2.2).1,w.2.1,(rot θ w.1 w.2.2).2)

private noncomputable def zy (θ : ℝ) (w : Space) : Space :=
  (w.1,(rot θ w.2.2 w.2.1).2,(rot θ w.2.2 w.2.1).1)

private theorem xy_inj (θ : ℝ) : Injective (xy θ) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  obtain ⟨h₁,h₂,h₃⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (rot_injective θ (a₁ := (x,y)) (a₂ := (a,b)) (Prod.ext h₁ h₂))
  rw [show z = c from h₃]

private theorem xz_inj (θ : ℝ) : Injective (xz θ) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  obtain ⟨h₁,h₂,h₃⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (rot_injective θ (a₁ := (x,z)) (a₂ := (a,c)) (Prod.ext h₁ h₃))
  rw [show y = b from h₂]

private theorem zy_inj (θ : ℝ) : Injective (zy θ) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  obtain ⟨h₁,h₂,h₃⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (rot_injective θ (a₁ := (z,y)) (a₂ := (c,b)) (Prod.ext h₃ h₂))
  rw [show x = a from h₁]

private noncomputable def shear (s : ℝ) (w : Space) : Space := (w.1-s*w.2.2,w.2)

private theorem shear_inj (s : ℝ) : Injective (shear s) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ h
  obtain ⟨h,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (sub_left_injective h) rfl

private noncomputable def rotations (a b c s : ℝ) (w : Space) :=
  shear s (zy c (xz b (xy a w)))

private theorem rotations_inj (a b c s : ℝ) : Injective (rotations a b c s) :=
  (shear_inj s).comp ((zy_inj c).comp ((xz_inj b).comp (xy_inj a)))

private noncomputable def rotationsL (a b c s : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := rotations a b c s
      map_add' := by
        rintro ⟨x,y,z⟩ ⟨X,Y,Z⟩
        ext <;> simp [rotations,shear,zy,xz,xy,rot] <;> ring
      map_smul' := by
        rintro r ⟨x,y,z⟩
        ext <;> simp [rotations,shear,zy,xz,xy,rot] <;> ring }

/-- Smooth family of ambient linear automorphisms aligning a marked tangent basis with
the positive picture axes. -/
theorem exists_rectifying_linear_path (L : (ℝ × ℝ) →L[ℝ] Space) (hi : Injective L) :
    ∃ (A : ℝ → Space →L[ℝ] Space) (w h : ℝ), 0 < w ∧ 0 < h ∧
      ContDiff ℝ ∞ (uncurry (fun t ↦ (A t : Space → Space))) ∧
      A 0 = ContinuousLinearMap.id ℝ Space ∧ (∀ t, Injective (A t)) ∧
      ∀ p : ℝ × ℝ, A 1 (L p) = (w*p.1,0,h*p.2) := by
  let u := L (1,0)
  let v := L (0,1)
  obtain ⟨a,r,_,ha⟩ := exists_rot u.1 u.2.1
  obtain ⟨b,w,hw,hb⟩ := exists_rot r u.2.2
  have hu : xz b (xy a u) = (w,0,0) := by simp [xy,xz,ha,hb]
  let M := rotationsL a b 0 0
  have m_eq (p : Space) : M p = xz b (xy a p) := by simp [M,rotationsL,rotations,shear,zy,rot_zero]
  have mu : M u = (w,0,0) := (m_eq u).trans hu
  have inj : Injective M := rotations_inj _ _ _ _
  have pos : 0 < w := hw.lt_of_ne' (fun he ↦ by
    have eq : M (L (1,0)) = M (L 0) := by rw [mu,he,map_zero,map_zero]; rfl
    exact one_ne_zero (congrArg Prod.fst (hi (inj eq))))
  obtain ⟨c,h,hh,hc⟩ := exists_rot (M v).2.2 (M v).2.1
  let N := rotationsL a b c 0
  have n_eq (p : Space) : N p = zy c (M p) := by simp [N,rotationsL,rotations,shear,m_eq]
  have nu : N u = (w,0,0) := by simp [n_eq,mu,zy,rot]
  have nv : N v = ((M v).1,0,h) := by simp [n_eq,zy,hc]
  have posh : 0 < h := hh.lt_of_ne' (fun zero ↦ by
    have eq : N (L ((M v).1/w,0)) = N (L (0,1)) := by
      have hv : ((M v).1/w,(0:ℝ)) = ((M v).1/w) • ((1,0) : ℝ × ℝ) := by simp
      rw [hv,map_smul,map_smul,nu,nv,zero]
      ext <;> simp [div_mul_cancel₀ _ pos.ne']
    exact zero_ne_one (congrArg Prod.snd (hi (rotations_inj a b c 0 eq))))
  let s := (M v).1/h
  let A t := rotationsL (t*a) (t*b) (t*c) (t*s)
  have a₁ (p : Space) : A 1 p = shear s (N p) := by
    simp [A,N,rotationsL,rotations,shear]
  have smooth : ContDiff ℝ ∞ (uncurry (fun t ↦ (A t : Space → Space))) := by
    change ContDiff ℝ ∞ (fun p : ℝ × Space ↦ rotations (p.1*a) (p.1*b) (p.1*c) (p.1*s) p.2)
    unfold rotations shear zy xz xy rot
    fun_prop
  refine ⟨A,w,h,pos,posh,smooth,?_,fun t ↦ rotations_inj ..,fun p ↦ ?_⟩
  · apply ContinuousLinearMap.ext
    intro p
    change rotations (0*a) (0*b) (0*c) (0*s) p = p
    simp [rotations,shear,zy,xz,xy,rot_zero]
  · have decomp : p = p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [decomp,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    rw [a₁,a₁,nu,nv]
    ext <;> simp [shear, s, div_mul_cancel₀ _ posh.ne',mul_comm]

end Turaev94.RibbonGraphs.Coupon
