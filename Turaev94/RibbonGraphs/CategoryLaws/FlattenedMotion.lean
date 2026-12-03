/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.BoundaryNormal
public import Turaev94.RibbonGraphs.CategoryLaws.CollarCoordinate

/-!
# Conjugating a slab motion by a flat boundary coordinate

The conjugate extends smoothly by the identity below the bottom plane.
It is an ambient isotopy on the entire slab, with inverse obtained by
applying the same construction to the inverse motion.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter
open scoped Topology ContDiff

/-- An ambient isotopy preserves positive height in the closed slab. -/
theorem planeMotion_pos (I : AmbientIsotopy) (x : Space) {z : ℝ} (hz : z ∈ Ioc 0 1) :
    0 < (I.planeMotion (x,z)).2.2 := by
  have ht : (Real.smoothTransition x.1 : ℝ) ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hs : (x.2.1,x.2.2,z) ∈ slab := ⟨hz.1.le,hz.2⟩
  have hp : I.planeMotion (x,z) ∈ slab := I.maps_slab _ ht hs
  refine lt_of_le_of_ne hp.1 fun eq ↦ ?_
  have h := I.symm.fixed _ ht (I.planeMotion (x,z)) (.inl eq.symm)
  have inv := I.left_inv _ ht _ hs
  change I.backward (_,I.planeMotion (x,z)) = _ at h inv
  have bad := congrArg (fun v : Space ↦ v.2.2) (inv.symm.trans h)
  exact hz.1.ne (bad.trans eq.symm).symm

/-- Change coordinates at the bottom plane and extend the normal component by the identity. -/
noncomputable def liftPlane (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (p : Space × ℝ) : Space :=
  let q := I.planeMotion (p.1,collarDown d p.2)
  (q.1,q.2.1,if 0 < p.2 then (if p.2 ≤ 1 then collarUp hd q.2.2 else q.2.2) else p.2)

theorem liftPlane_nonpos (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (x : Space) {z : ℝ} (hz : z ≤ 0) :
    I.liftPlane hd (x,z) = (x.2.1,x.2.2,z) := by
  simp [liftPlane,collarDown_nonpos hd hz,I.planeMotion_zero,hz.not_gt]

theorem liftPlane_on_slab (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (x : Space) {z : ℝ}
    (hz : z ∈ Icc 0 1) :
    I.liftPlane hd (x,z) = let q := I.planeMotion (x,collarDown d z)
      (q.1,q.2.1,collarUp hd q.2.2) := by
  obtain eq|pos := hz.1.eq_or_lt
  · rw [← eq,liftPlane_nonpos I hd x le_rfl,collarDown_zero hd,I.planeMotion_zero]
    simp [collarUp_zero hd]
  · simp [liftPlane,pos,hz.2]

theorem smooth_liftPlane (I : AmbientIsotopy) {d : ℝ} (hd : 0 < d) (d1 : d < 1) :
    ContDiff ℝ ∞ (I.liftPlane hd) := by
  let q (p : Space × ℝ) := I.planeMotion (p.1,collarDown d p.2)
  have sq : ContDiff ℝ ∞ q := I.smooth_planeMotion.comp (contDiff_fst.prodMk ((smooth_collarDown d).comp contDiff_snd))
  apply sq.fst.prodMk (sq.snd.fst.prodMk _)
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x,z⟩
  change ContDiffAt ℝ ∞ (fun p : Space × ℝ ↦ if 0 < p.2 then (if p.2 ≤ 1 then collarUp hd (q p).2.2 else (q p).2.2) else p.2) (x,z)
  rcases lt_trichotomy z 0 with neg|rfl|pos
  · apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds neg] with p hp
    rw [ite_eq_right hp.not_gt]
  · obtain ⟨a,sa,fac,ap⟩ := I.exists_positive_normal_factor
    have germ := contDiffAt_conjugate_collar_zero hd (exists_collarHeight_inverse hd).choose_spec.2.1 sa x (ap x)
    apply germ.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (show (0:ℝ) < 1 by norm_num)] with p hp
    simp only [hp.le,ite_true]
    rw [show (q p).2.2 = _ from fac (p.1,collarDown d p.2)]
    rfl
  · rcases lt_trichotomy z 1 with lt|rfl|gt
    · have qpos := I.planeMotion_pos x (show collarDown d z ∈ Ioc 0 1 from
        ⟨collarDown_pos hd pos,(collarDown_mem hd d1.le ⟨pos.le,lt.le⟩).2⟩)
      apply ((contDiffAt_collarUp hd qpos).comp (x,z) sq.snd.snd.contDiffAt).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds pos,
        (isOpen_lt continuous_snd continuous_const).mem_nhds lt] with p hp hp'
      simp [hp,hp'.le]
    · have q1 : (q (x,1)).2.2 = 1 := by
        dsimp only [q]
        rw [collarDown_outer hd d1.le]
        exact congrArg (fun v : Space ↦ v.2.2) (I.fixed _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
          (x.2.1,x.2.2,1) (.inr rfl))
      apply sq.snd.snd.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds pos,
        continuousAt_const.eventually_lt sq.snd.snd.continuous.continuousAt (show d < (q (x,1)).2.2 by rwa [q1])] with p hp good
      simp [hp,collarUp_outer hd good.le]
    · apply sq.snd.snd.contDiffAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds gt] with p hp
      simp [zero_lt_one.trans hp,hp.not_ge]

end Turaev94.RibbonGraphs.AmbientIsotopy

