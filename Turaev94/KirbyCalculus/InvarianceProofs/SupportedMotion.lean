/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.LocalDisplacement
import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink
import Mathlib.Topology.Connected.Clopen

/-!
# Extending a parametrized motion by small displacements

A compactly supported smooth spatial extension of the parametrized motion at
each time gives an ambient isotopy carrying its two ends. A bound on the spatial
derivative suffices for small time steps. Connectedness of the time interval
then permits any finite displacement along it.
-/

@[expose] public section

namespace Turaev94

open RibbonGraphs KirbyCalculus Set Filter Function Topology Real
open scoped ContDiff

namespace KirbyCalculus.SpaceIsotopy

/-- The inverse spatial diffeomorphism at each time of a Euclidean isotopy. -/
def symm (I : SpaceIsotopy) : SpaceIsotopy where
  forward := I.backward
  backward := I.forward
  smooth := I.smooth_inv
  smooth_inv := I.smooth
  left_inv := I.right_inv
  right_inv := I.left_inv
  start p := (congrArg (fun q ↦ I.backward (0,q)) (I.start p)).symm.trans
    (I.left_inv 0 ⟨le_rfl,zero_le_one⟩ p)


private abbrev Level := Icc (0 : ℝ) 1

variable {α : Type*}

/-- Spatial extensions of the motion from each base time, vanishing outside
a compact subset and outside the chosen open neighborhood. -/
def HasLocalExtensions (X : Icc (0 : ℝ) 1 → α → Space) (U : Set Space) : Prop :=
  ∀ r, ∃ (F : ℝ × Space → Space) (K : Set Space), ContDiff ℝ ∞ F ∧ IsCompact K ∧
    (∀ t p, p ∉ U ∩ K → F (t,p) = 0) ∧ ∀ (w : Icc (0 : ℝ) 1) s, F (w,X r s) = X w s

private def Reachable (X : Level → α → Space) (U : Set Space) (r v : Level) : Prop :=
  ∃ I : SpaceIsotopy, (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, I.forward (t,p) = p) ∧
    ∀ s, I.forward (1,X r s) = X v s

private theorem Reachable.symm {X : Level → α → Space} {U : Set Space} {r v : Level}
    (h : Reachable X U r v) : Reachable X U v r := by
  obtain ⟨I,fix,curve⟩ := h
  refine ⟨I.symm,fun t ht p hp ↦ ?_,fun s ↦ ?_⟩
  · change I.backward (t,p) = p
    calc _ = I.backward (t,I.forward (t,p)) := congrArg (fun q ↦ I.backward (t,q)) (fix t ht p hp).symm
         _ = p := I.left_inv t ht p
  · change I.backward (1,_) = _
    rw [← curve,I.left_inv 1 ⟨zero_le_one,le_rfl⟩]

private theorem Reachable.trans {X : Level → α → Space} {U : Set Space} {r v w : Level}
    (h : Reachable X U r v) (k : Reachable X U v w) : Reachable X U r w := by
  obtain ⟨I,fix,curve⟩ := h
  obtain ⟨J,fix',curve'⟩ := k
  exact ⟨I.trans J,fun t ht p hp ↦ (congrArg (fun x ↦ J.forward (t,x)) (fix t ht p hp)).trans
    (fix' t ht p hp),fun s ↦ (congrArg (fun x ↦ J.forward (1,x)) (curve s)).trans (curve' s)⟩

private theorem eventually_reachable (X : Level → α → Space) (r : Level) {U : Set Space}
    (localExt : HasLocalExtensions X U) : ∀ᶠ v in 𝓝 r, Reachable X U r v := by
  obtain ⟨F,K,sm,compact,away,val⟩ := localExt r
  let f (v : ℝ) (x : Space) := F (v,x) - F (r,x)
  have smooth : ContDiff ℝ ∞ (uncurry f) := sm.sub (sm.comp (contDiff_const.prodMk contDiff_snd))
  let dg (p : ℝ × Space) := fderiv ℝ (f p.1) p.2
  have cont : Continuous dg :=
    ((smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv (n := 0) contDiff_snd (by simp)).continuous
  have good : ∀ᶠ w in 𝓝 r.val, ∀ x ∈ K, ‖dg (w,x)‖ < 1/2 := by
    apply compact.eventually_forall_of_forall_eventually
    intro x _
    have hz : dg (r.val,x) = 0 := by simp [dg,f]
    exact (isOpen_lt cont.norm continuous_const).mem_nhds (by change ‖dg (r.val,x)‖ < 1/2; rw [hz,norm_zero]; norm_num)
  filter_upwards [continuous_subtype_val.continuousAt.eventually good] with v hv
  have hf : ContDiff ℝ ∞ (f v.val) := smooth.comp (contDiff_const.prodMk contDiff_id)
  have zero (x : Space) (no : x ∉ U ∩ K) : f v x = 0 := by simp [f,away _ _ no]
  obtain ⟨I,he,fix⟩ := SpaceIsotopy.exists_of_small_displacement _ hf (fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hv x hx).le
    · have hzero : f v.val =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact zero y (fun mem ↦ hy mem.2)
      rw [hzero.fderiv_eq,fderiv_const_apply,norm_zero]
      norm_num)
  exact ⟨I,fun _ _ p hp ↦ fix _ _ (zero p fun h ↦ hp h.1),fun s ↦ by rw [he]; simp [f,val]⟩

/-- Extend the parametrized motion to a smooth global ambient isotopy at its
endpoint, fixing the complement of the given neighborhood at all times. -/
theorem exists_of_local_extensions {X : Icc (0 : ℝ) 1 → α → Space} {U : Set Space}
    (localExt : HasLocalExtensions X U) (r v : Icc (0 : ℝ) 1) :
    ∃ I : SpaceIsotopy, (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ U, I.forward (t,p) = p) ∧
      ∀ s, I.forward (1,X r s) = X v s := by
  let S := {w | Reachable X U r w}
  have clopen : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro w hw
      filter_upwards [eventually_reachable X w localExt] with z hz
      exact fun h ↦ hw (Reachable.trans h hz.symm)
    · apply isOpen_iff_mem_nhds.mpr
      intro w hw
      exact (eventually_reachable X w localExt).mono fun _ hz ↦ Reachable.trans hw hz
  have hr : r ∈ S := ⟨SpaceIsotopy.refl,fun _ _ _ _ ↦ rfl,fun _ ↦ rfl⟩
  rcases isClopen_iff.mp clopen with empty | full
  · rw [empty] at hr
    exact hr.elim
  · exact (show v ∈ S from full ▸ mem_univ v)

end KirbyCalculus.SpaceIsotopy

end Turaev94
