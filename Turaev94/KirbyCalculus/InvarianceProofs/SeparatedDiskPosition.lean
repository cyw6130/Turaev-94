/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.HandleSlide
public import Turaev94.KirbyCalculus.InvarianceProofs.CurledCircle
import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
import Turaev94.KirbyCalculus.InvarianceProofs.KirbyCircleProjection
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moving a separated Kirby disk in the complement of a surgery pair

Lift the disk beyond the depth of the compact pair by a shear supported in
its picture neighborhood. At that depth a second ambient motion puts the disk
at any prescribed picture center and positive scale. Each motion fixes the
link and every point of the colored graph.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SurgeryPair.SeparatedDisk

open CategoryTheory RibbonGraphs Set Metric Real
open scoped ContDiff

noncomputable section

private def project (p : Space) : ℂ := ⟨p.1,p.2.2⟩

private theorem smooth_project : ContDiff ℝ ∞ project := by
  unfold project
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).mul contDiff_const)

private def liftDisk {c : ℂ} (b : ContDiffBump c) (d : ℝ) : SpaceIsotopy where
  forward v := (v.2.1, v.2.2.1 + v.1 * d * b (project v.2), v.2.2.2)
  backward v := (v.2.1, v.2.2.1 - v.1 * d * b (project v.2), v.2.2.2)
  smooth := by
    have h : ContDiff ℝ ∞ (fun v : ℝ × Space ↦ b (project v.2)) :=
      b.contDiff.comp (smooth_project.comp contDiff_snd)
    exact contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add
      ((contDiff_fst.mul contDiff_const).mul h)).prodMk contDiff_snd.snd.snd)
  smooth_inv := by
    have h : ContDiff ℝ ∞ (fun v : ℝ × Space ↦ b (project v.2)) :=
      b.contDiff.comp (smooth_project.comp contDiff_snd)
    exact contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.sub
      ((contDiff_fst.mul contDiff_const).mul h)).prodMk contDiff_snd.snd.snd)
  left_inv t _ p := by simp [project]
  right_inv t _ p := by simp [project]
  start p := by simp

private def planeMotion (c dest : ℂ) (scale cutoff : ℝ) : SpaceIsotopy := by
  let w (v : ℝ × Space) := v.1 * smoothTransition (v.2.2.1 - cutoff)
  let k (v : ℝ × Space) := exp (w v * log scale)
  have hw : ContDiff ℝ ∞ w := contDiff_fst.mul (smoothTransition.contDiff.comp (by fun_prop))
  have hk : ContDiff ℝ ∞ k := (hw.mul contDiff_const).exp
  have hn : ∀ v, k v ≠ 0 := fun _ ↦ exp_ne_zero _
  refine {
    forward := fun v ↦ (c.re + w v * (dest.re-c.re) + k v * (v.2.1-c.re), v.2.2.1,
      c.im + w v * (dest.im-c.im) + k v * (v.2.2.2-c.im))
    backward := fun v ↦ (c.re + (v.2.1 - (c.re + w v * (dest.re-c.re))) / k v, v.2.2.1,
      c.im + (v.2.2.2 - (c.im + w v * (dest.im-c.im))) / k v)
    smooth := by fun_prop
    smooth_inv := by fun_prop (disch := exact hn)
    left_inv := ?_
    right_inv := ?_
    start := ?_ }
  · intro t _ p
    dsimp [k,w]
    ext <;> field_simp <;> ring
  · intro t _ p
    dsimp [k,w]
    ext <;> field_simp <;> ring
  · intro p
    simp [k,w]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ} {P : SurgeryPair C m}

private theorem compact_pair (P : SurgeryPair C m) : IsCompact (range P.link.lifted ∪ P.graph.surface.support) := by
  have hr : range P.link.lifted = ⋃ i, range (P.link.curve i) := by
    apply Subset.antisymm
    · rintro p ⟨⟨i,t⟩,rfl⟩
      exact mem_iUnion.mpr ⟨i,t.val,rfl⟩
    · exact iUnion_subset P.link.range_curve_subset_range_lifted
  rw [hr]
  exact (isCompact_iUnion P.link.isCompact_range_curve).union P.graph.surface.isCompact

private theorem exists_cutoff (disk : P.SeparatedDisk) :
    ∃ b : ContDiffBump disk.center, (∀ z ∈ closedBall disk.center disk.radius, b z = 1) ∧
      ∀ p ∈ range P.link.lifted ∪ P.graph.surface.support, b (project p) = 0 := by
  let S := range P.link.lifted ∪ P.graph.surface.support
  have apart : ∀ p ∈ S, disk.radius < dist (project p) disk.center := by
    rintro _ (⟨a,rfl⟩|h)
    · exact disk.outside_link a
    · exact disk.outside_graph _ h
  obtain ⟨r,larger,outside⟩ : ∃ r > disk.radius, ∀ p ∈ S, r ≤ dist (project p) disk.center := by
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp,least⟩ := (compact_pair P).exists_isMinOn ne
        (smooth_project.continuous.dist continuous_const).continuousOn
      exact ⟨_,apart p hp,fun q hq ↦ least hq⟩
    · exact ⟨_,lt_add_one _,fun p hp ↦ (ne ⟨p,hp⟩).elim⟩
  let b : ContDiffBump disk.center := ⟨disk.radius,r,disk.positive,larger⟩
  exact ⟨b,fun _ hz ↦ b.one_of_mem_closedBall hz,fun _ hp ↦ b.zero_of_le_dist (outside _ hp)⟩

/-- Move the entire planar spanning disk to a chosen picture center at a chosen
positive scale, simultaneously fixing all points of the original surgery pair.
The final depth is strictly greater than that of every original point. -/
theorem exists_isotopy_moving_disk (disk : P.SeparatedDisk) (dest : ℂ) {scale : ℝ} (hs : 0 < scale) :
    ∃ (J : SpaceIsotopy) (d : ℝ),
      (∀ p ∈ range P.link.lifted ∪ P.graph.surface.support, p.2.1 < d ∧
        ∀ t, J.forward (t,p) = p) ∧
      ∀ z ∈ closedBall disk.center disk.radius, J.forward (1,z.re,0,z.im) =
        (dest.re + scale * (z.re-disk.center.re),d,dest.im + scale * (z.im-disk.center.im)) := by
  let S := range P.link.lifted ∪ P.graph.surface.support
  have compact := compact_pair P
  obtain ⟨b,onDisk,offDisk⟩ := disk.exists_cutoff
  obtain ⟨B,_,bound⟩ := compact.isBounded.subset_closedBall_lt 0 0
  have depth : ∀ p ∈ S, p.2.1 ≤ B := by
    intro p hp
    have hb := mem_closedBall.mp (bound hp)
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff,max_le_iff] at hb
    exact (le_abs_self _).trans hb.2.1
  let J := (liftDisk b (B+1)).trans (planeMotion disk.center dest scale B)
  refine ⟨J,B+1,fun p hp ↦ ⟨(depth _ hp).trans_lt (lt_add_one _),fun t ↦ ?_⟩,?_⟩
  · have hb := offDisk _ hp
    have hw := smoothTransition.zero_of_nonpos (sub_nonpos.mpr (depth _ hp))
    simp [J,SpaceIsotopy.trans,liftDisk,planeMotion,hb,hw]
  · intro z hz
    have hb := onDisk z hz
    have hp : project (z.re,0,z.im) = z := Complex.ext rfl rfl
    simp [J,SpaceIsotopy.trans,liftDisk,planeMotion,hp,hb,exp_log hs]


/-- Transport an inserted component between any two separated disks of the
same pair. The endpoint preserves its angular parameter and the motion fixes
the original link and the colored graph pointwise. -/
theorem exists_isotopy_between_disks (disk target : P.SeparatedDisk) (s : KirbySign) :
    ∃ J : SpaceIsotopy,
      (∀ t p, p ∈ range P.link.lifted ∪ P.graph.surface.support → J.forward (t,p) = p) ∧
      ∀ θ, J.forward (1,(P.insertKirbyCircle disk s).link.curve 0 θ) =
        (P.insertKirbyCircle target s).link.curve 0 θ := by
  let k := target.radius / disk.radius
  obtain ⟨J,d,fixed,moved⟩ := disk.exists_isotopy_moving_disk target.center
    (show 0 < k from div_pos target.positive disk.positive)
  obtain ⟨b,onDisk,offDisk⟩ := target.exists_cutoff
  refine ⟨J.trans (liftDisk b (-d)),?_,?_⟩
  · intro t p hp
    change (liftDisk b (-d)).forward (t,J.forward (t,p)) = p
    rw [(fixed p hp).2 t]
    simp [liftDisk,offDisk p hp]
  · intro θ
    let z := circleMap disk.center disk.radius θ
    let w := circleMap target.center target.radius θ
    have hz := (circleMap_mem_sphere disk.center disk.positive.le θ)
    have hw := (circleMap_mem_sphere target.center target.positive.le θ)
    have move := moved z (sphere_subset_closedBall hz)
    have coordinate (c : ℂ) (r : ℝ) :
        (circleMap c r θ).re - c.re = r * cos θ ∧ (circleMap c r θ).im - c.im = r * sin θ :=
      ⟨(congrArg Complex.re (circleMap_sub_center c r θ)).trans (circleMap_zero_re r θ),
       (congrArg Complex.im (circleMap_sub_center c r θ)).trans (circleMap_zero_im r θ)⟩
    have atTarget : (target.center.re + k * (z.re-disk.center.re), d,
        target.center.im + k * (z.im-disk.center.im)) = (w.re,d,w.im) := by
      obtain ⟨hx,hy⟩ := coordinate target.center target.radius
      dsimp only [z,w,k]
      rw [(coordinate disk.center disk.radius).1,(coordinate disk.center disk.radius).2]
      ext <;> dsimp <;> field_simp [disk.positive.ne'] <;> linarith
    have hb := onDisk w (sphere_subset_closedBall hw)
    change (liftDisk b (-d)).forward (1,J.forward (1,z.re,-(0 : ℝ),z.im)) = (w.re,-(0 : ℝ),w.im)
    rw [neg_zero,move,atTarget]
    have pw : project (w.re,d,w.im) = w := Complex.ext rfl rfl
    simp [liftDisk,pw,hb]

/-- Curl the separated component in a prescribed second disk. The entire
original pair stays fixed, even if the two disks overlap in the picture. -/
theorem exists_isotopy_curledUnknot_at (disk target : P.SeparatedDisk) (s : KirbySign) :
    ∃ J : SpaceIsotopy,
      (∀ t p, p ∈ range P.link.lifted ∪ P.graph.surface.support → J.forward (t,p) = p) ∧
      ∀ θ, J.forward (1,(P.insertKirbyCircle disk s).link.curve 0 θ) =
        (s.curledUnknot target.center target.radius target.positive).curve 0 θ := by
  obtain ⟨J,jfix,jcore⟩ := disk.exists_isotopy_between_disks target s
  obtain ⟨K,kfix,kcore⟩ := target.exists_isotopy_curledUnknot s
  refine ⟨J.trans K,?_,fun θ ↦ (congrArg (fun p ↦ K.forward (1,p)) (jcore θ)).trans (kcore θ)⟩
  intro t p hp
  change K.forward (t,J.forward (t,p)) = p
  rw [jfix t p hp]
  apply kfix
  rcases hp with ⟨⟨i,θ⟩,rfl⟩|h
  · exact Or.inl (mem_iUnion.mpr ⟨i,θ.val,rfl⟩)
  · exact Or.inr h

/-- Put the signed curl into the middle half of the slab, to the left of the
original pair. The original components and graph keep their exact positions. -/
theorem exists_isotopy_curledUnknot_left (disk : P.SeparatedDisk) (s : KirbySign) :
    ∃ (target : P.SeparatedDisk) (J : SpaceIsotopy), target.radius = 1/4 ∧ target.center.im = 1/2 ∧
      (∀ p ∈ range P.link.lifted ∪ P.graph.surface.support,
        target.center.re + 1 < p.1 ∧ ∀ t, J.forward (t,p) = p) ∧
      ∀ θ, J.forward (1,(P.insertKirbyCircle disk s).link.curve 0 θ) =
        (s.curledUnknot target.center target.radius target.positive).curve 0 θ := by
  let S := range P.link.lifted ∪ P.graph.surface.support
  obtain ⟨B,_,bound⟩ := (compact_pair P).isBounded.subset_closedBall_lt 0 0
  let c : ℂ := ⟨-B-2,1/2⟩
  have left : ∀ p ∈ S, c.re + 1 < p.1 := by
    intro p hp
    have h := mem_closedBall.mp (bound hp)
    rw [dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le] at h
    change -B-2+1 < p.1
    linarith [h.1.1]
  have outside (p : Space) (hp : p ∈ S) : 1/4 < dist (project p) c := by
    have real := Complex.abs_re_le_norm (project p - c)
    rw [Complex.dist_eq]
    have hx : (project p - c).re = p.1 - c.re := rfl
    rw [hx] at real
    linarith [left p hp,le_abs_self (p.1-c.re)]
  let target : P.SeparatedDisk := {
    center := c
    radius := 1/4
    positive := by norm_num
    outside_link := fun a ↦ outside _ (.inl ⟨a,rfl⟩)
    outside_graph := fun p hp ↦ outside p (.inr hp) }
  obtain ⟨J,fixed,core⟩ := disk.exists_isotopy_curledUnknot_at target s
  exact ⟨target,J,rfl,rfl,fun p hp ↦ ⟨left p hp,fun t ↦ fixed t p hp⟩,core⟩

end

end Turaev94.KirbyCalculus.SurgeryPair.SeparatedDisk
