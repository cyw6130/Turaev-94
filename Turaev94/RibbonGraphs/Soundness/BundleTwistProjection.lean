/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwistCores
import Turaev94.RibbonGraphs.RealizationProofs.CurlCritical

/-!
# The standard projection of the orbital braid

The head crosses one tooth of the tail at a time. The outward crossing is
read with the head initially on the left. On the return the same tooth is
initially on the left. Both crossings have the sign of the orbital turn.
-/

@[expose] public section

noncomputable section

namespace Turaev94.RibbonGraphs.BundleTwist

open Set CategoryTheory Twist StandardProjection

def parameter (k : ℕ) (b : Bool) (j : Fin k) : Icc (0:ℝ) 1 :=
  ⟨crossingLevel k b j,by
    have h := (crossingLevel_spec k b j).1
    cases b <;> constructor <;> linarith [h.1,h.2]⟩

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable (i : CrossingSign) (a : SignedColor C) (s : List (SignedColor C))

abbrev headPoint (b : Bool) (j : Fin s.length) := point i a s 0 (parameter _ b j)
abbrev tailPoint (b : Bool) (j l : Fin s.length) := point i a s l.succ (parameter _ b j)

theorem head_location (b : Bool) (j : Fin s.length) :
    (orbitalSurface i a s).surface.location (headPoint i a s b j) = (1,crossingLevel _ b j) := by
  rw [point_location]
  simp [xShift,parameter]

theorem tail_location (b : Bool) (j l : Fin s.length) :
    (orbitalSurface i a s).surface.location (tailPoint i a s b j l) = ((1:ℝ) + l.val - j.val,crossingLevel _ b j) := by
  rw [point_location]
  simp only [xShift,Fin.succ_ne_zero,ite_false,parameter,Fin.val_succ,Nat.cast_succ,(crossingLevel_spec _ b j).2]
  congr 1
  ring

theorem paired_location (b : Bool) (j : Fin s.length) :
    (orbitalSurface i a s).surface.location (headPoint i a s b j) = (orbitalSurface i a s).surface.location (tailPoint i a s b j j) := by
  rw [head_location,tail_location,add_sub_cancel_right]

theorem level_fiber (b : Bool) (j : Fin s.length) (p : (orbitalSurface i a s).surface.CorePoint)
    (hz : ((orbitalSurface i a s).surface.location p).2 = crossingLevel _ b j) :
    p = headPoint i a s b j ∨ ∃ l, p = tailPoint i a s b j l := by
  obtain ⟨l,u,rfl⟩ := all_points i a s p
  rw [point_location] at hz
  obtain rfl : u = parameter _ b j := Subtype.ext hz
  induction l using Fin.cases with
  | zero => exact .inl rfl
  | succ l => exact .inr ⟨l,rfl⟩

theorem meeting {p q : (orbitalSurface i a s).surface.CorePoint} (ne : p ≠ q)
    (eq : (orbitalSurface i a s).surface.location p = (orbitalSurface i a s).surface.location q) :
    ∃ b j, (p = headPoint i a s b j ∧ q = tailPoint i a s b j j) ∨
      (q = headPoint i a s b j ∧ p = tailPoint i a s b j j) := by
  have pair (j : Fin s.length) (u : Icc (0:ℝ) 1)
      (h : (orbitalSurface i a s).surface.location (point i a s 0 u) =
        (orbitalSurface i a s).surface.location (point i a s j.succ u)) :
      ∃ b, u = parameter _ b j := by
    simp only [point_location,xShift,Fin.succ_ne_zero,ite_false,ite_true,Fin.val_zero,Fin.val_succ,
      Nat.cast_zero,Nat.cast_succ,Prod.mk.injEq,and_true] at h
    obtain e|e := (advance_eq_iff _ j u.val).mp (by linarith)
    · exact ⟨true,Subtype.ext e⟩
    · exact ⟨false,Subtype.ext e⟩
  obtain ⟨k,u,rfl⟩ := all_points i a s p
  obtain ⟨l,v,rfl⟩ := all_points i a s q
  obtain rfl : u = v := Subtype.ext (by simpa only [point_location] using congrArg Prod.snd eq)
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ l => obtain ⟨b,rfl⟩ := pair l u eq; exact ⟨b,l,.inl ⟨rfl,rfl⟩⟩
  | succ k =>
    induction l using Fin.cases with
    | zero => obtain ⟨b,rfl⟩ := pair k u eq.symm; exact ⟨b,k,.inr ⟨rfl,rfl⟩⟩
    | succ l =>
      have hx := congrArg Prod.fst eq
      simp only [point_location,xShift,Fin.succ_ne_zero,ite_false,Fin.val_succ,Nat.cast_succ] at hx
      obtain rfl : k = l := Fin.ext (by exact_mod_cast (show (k.val:ℝ) = l.val by linarith))
      exact (ne rfl).elim

theorem head_tangent (b : Bool) (j : Fin s.length) :
    (orbitalSurface i a s).surface.tangent (headPoint i a s b j) = (0,1) := by
  rw [point_tangent]
  rw [show xShift s.length 0 = fun _ ↦ (0:ℝ) by funext; simp [xShift]]
  simp

theorem tail_tangent (b : Bool) (j : Fin s.length) :
    (orbitalSurface i a s).surface.tangent (tailPoint i a s b j j) = (-deriv (advance s.length) (crossingLevel _ b j),1) := by
  rw [point_tangent]
  rw [show xShift s.length j.succ = fun z ↦ -(advance s.length z) by funext; simp [xShift]]
  simp [parameter]

theorem velocity_sign (k : ℕ) (b : Bool) (j : Fin k) :
    if b then 0 < deriv (advance k) (crossingLevel k b j) else deriv (advance k) (crossingLevel k b j) < 0 := by
  have hm := (crossingLevel_spec k b j).1
  rw [deriv_advance]
  cases b with
  | false =>
    have hd := Curl.crossingTime_deriv_pos ⟨by linarith [hm.1],hm.2⟩
    exact mul_neg_of_pos_of_neg (by dsimp [offset]; positivity) (mul_neg_of_neg_of_pos (sin_return hm) (by positivity))
  | true =>
    have hd := Curl.crossingTime_deriv_pos ⟨hm.1,by linarith [hm.2]⟩
    have hs := sin_outward hm
    dsimp [offset]; positivity

theorem depth_order (b : Bool) (j : Fin s.length) :
    let h := (orbitalSurface i a s).surface.depthCoord (headPoint i a s b j)
    let t := (orbitalSurface i a s).surface.depthCoord (tailPoint i a s b j j)
    if (match i with | .pos => b | .neg => !b) then h < t else t < h := by
  dsimp only
  rw [point_depth,point_depth]
  have h := (crossingLevel_spec _ b j).1
  have d : 0 < offset s.length := by dsimp [offset]; positivity
  cases b <;> cases i <;> simp only [yShift,turns,Fin.succ_ne_zero,ite_false,ite_true,Int.cast_one,
    Int.cast_neg,mul_one,mul_neg,parameter,Bool.not_true,Bool.not_false,Bool.false_eq_true] <;>
    first | exact mul_pos d (sin_outward h) | exact mul_neg_of_pos_of_neg d (sin_return h) |
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr d) (sin_outward h) |
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr d) (sin_return h)

def projection : StandardProjection (orbitalSurface i a s) where
  frame q := q.elim0
  flat q := q.elim0
  disjoint_frames q := q.elim0
  band_blackboard := orbital_blackboard i a s
  annulus_blackboard q := q.elim0
  coupon_blackboard q := q.elim0
  regular p h := one_ne_zero ((tangent_height i a s p).symm.trans (congrArg Prod.snd h))
  separated_depth p q ne eq := by
    obtain ⟨b,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := meeting i a s ne eq <;>
      have hd := depth_order i a s b j <;> cases i <;> cases b <;> first | exact hd.ne | exact hd.ne'
  double_points p q r h hr := by
    have ne : p ≠ q := fun e ↦ h.2.ne (congrArg (orbitalSurface i a s).surface.depthCoord e)
    have fiber (b : Bool) (j : Fin s.length)
        (eq : (orbitalSurface i a s).surface.location r = (orbitalSurface i a s).surface.location (headPoint i a s b j)) :
        r = headPoint i a s b j ∨ r = tailPoint i a s b j j := by
      rw [head_location] at eq
      obtain hr|⟨l,rfl⟩ := level_fiber i a s b j r (congrArg Prod.snd eq)
      · exact .inl hr
      · rw [tail_location] at eq
        obtain rfl : l = j := Fin.ext (by exact_mod_cast (show (l.val:ℝ) = j.val by linarith [congrArg Prod.fst eq]))
        exact .inr rfl
    obtain ⟨b,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := meeting i a s ne h.1
    · exact fiber b j hr
    · exact (fiber b j (hr.trans (paired_location ..).symm)).symm
  transverse p q h := by
    have ne : p ≠ q := fun e ↦ h.2.ne (congrArg (orbitalSurface i a s).surface.depthCoord e)
    obtain ⟨b,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := meeting i a s ne h.1 <;>
      rw [head_tangent,tail_tangent] <;> have v := velocity_sign _ b j <;>
      split at v <;> simp only [pictureArea,one_mul,mul_one,zero_sub,sub_zero,neg_neg,neg_ne_zero] <;>
      first | exact v.ne | exact v.ne'
  interior_crossings p q h := by
    have ne : p ≠ q := fun e ↦ h.2.ne (congrArg (orbitalSurface i a s).surface.depthCoord e)
    obtain ⟨b,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := meeting i a s ne h.1 <;> have m := (crossingLevel_spec _ b j).1 <;>
      change crossingLevel _ b j ∈ Ioo (0:ℝ) 1 ∧ crossingLevel _ b j ∈ Ioo (0:ℝ) 1 <;>
      cases b <;> constructor <;> constructor <;> linarith [m.1,m.2]
  coupon_contacts _ q := q.elim0

end Turaev94.RibbonGraphs.BundleTwist
