/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.SupportedMotion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localizing a Euclidean isotopy of compact closed graphs to the slab

Compress the compact track toward the middle plane and localize its motion.
At both ends the compression itself takes place inside the slab and can be
undone there. The resulting isotopy fixes both boundary planes.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SpaceIsotopy

open RibbonGraphs Real Set Function Filter Topology
open scoped ContDiff

private abbrev Level := Icc (0 : ℝ) 1
private def interiorSlab : Set Space := (fun p : Space ↦ p.2.2) ⁻¹' Ioo 0 1

private theorem restrict_to_slab (J : SpaceIsotopy)
    (fix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ interiorSlab, J.forward (t,p) = p) :
    ∃ I : AmbientIsotopy, I.forward = J.forward := by
  have bfix (t : ℝ) (ht : t ∈ Icc 0 1) (x : Space) (hx : x ∉ interiorSlab) :
      J.backward (t,x) = x := (congrArg (fun y ↦ J.backward (t,y)) (fix t ht x hx)).symm.trans (J.left_inv t ht _)
  have maps {f g : Space → Space} (left : LeftInverse g f) (fixed : ∀ p ∉ interiorSlab, g p = p) :
      MapsTo f slab slab := by
    intro x hx
    by_contra no
    have hout : f x ∉ interiorSlab := fun h ↦ no (Ioo_subset_Icc_self h)
    have same : f x = x := (fixed _ hout).symm.trans (left x)
    exact no (same.symm ▸ hx)
  exact ⟨{ forward := J.forward, backward := J.backward, smooth := J.smooth, smooth_inv := J.smooth_inv
           maps_slab := fun t ht ↦ maps (g := fun x ↦ J.backward (t,x)) (J.left_inv t ht) (bfix t ht)
           inv_maps_slab := fun t ht ↦ maps (g := fun x ↦ J.forward (t,x)) (J.right_inv t ht) (fix t ht)
           left_inv := fun t ht p _ ↦ J.left_inv t ht p
           right_inv := fun t ht p _ ↦ J.right_inv t ht p
           start := fun p _ ↦ J.start p
           fixed := fun t ht p eq ↦ fix t ht p fun h ↦ eq.elim h.1.ne' h.2.ne },rfl⟩

private theorem localize_track (J : SpaceIsotopy) {S : Set Space} (compact : IsCompact S)
    (inside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, J.forward (t,x) ∈ interiorSlab) :
    ∃ I : AmbientIsotopy, EqOn I.endpoint (fun x ↦ J.forward (1,x)) S := by
  let X (t : Level) (p : S) := J.forward (t,p)
  have ext : HasLocalExtensions X interiorSlab := by
    intro r
    let T := (fun x ↦ J.forward (r.val,x)) '' S
    have ct : IsCompact T := compact.image (J.smooth.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨R,bound⟩ := ct.isBounded.subset_ball (0 : Space)
    let U := interiorSlab ∩ Metric.ball (0 : Space) R
    have op : IsOpen U := (isOpen_Ioo.preimage continuous_snd.snd).inter Metric.isOpen_ball
    have sub : T ⊆ U := fun y hy ↦ ⟨by obtain ⟨x,hx,rfl⟩ := hy; exact inside _ r.property x hx,bound hy⟩
    obtain ⟨b,sm,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) op ct.isClosed sub
    let f (z : ℝ × Space) := b z.2 • J.forward (z.1,J.backward (r,z.2))
    have sf : ContDiff ℝ ∞ f := (sm.comp contDiff_snd).smul (J.smooth.comp
      (contDiff_fst.prodMk (J.smooth_inv.comp (contDiff_const.prodMk contDiff_snd))))
    refine ⟨f,Metric.closedBall 0 R,sf,isCompact_closedBall ..,fun t p hp ↦ ?_,fun w x ↦ ?_⟩
    · have hz : p ∉ Function.support b := by rw [supp]; exact fun h ↦ hp ⟨h.1,Metric.ball_subset_closedBall h.2⟩
      simp [f,notMem_support.mp hz]
    · change b (J.forward (r,x)) • J.forward (w,J.backward (r,J.forward (r,x))) = _
      rw [J.left_inv _ r.property,(one _).mp (mem_image_of_mem _ x.property),one_smul]
  obtain ⟨K,fix,ends⟩ := exists_of_local_extensions ext ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩
  obtain ⟨I,eq⟩ := restrict_to_slab K fix
  exact ⟨I,fun p hp ↦ by simpa [AmbientIsotopy.endpoint,eq,X,J.start] using ends ⟨p,hp⟩⟩

private noncomputable def compress (k : ℝ) (x : Space) : Space :=
  (x.1,x.2.1,1/2+k*(x.2.2-1/2))

private noncomputable def squeeze {k : ℝ} (_hk : 0 < k) : SpaceIsotopy where
  forward z := compress (exp (z.1*log k)) z.2
  backward z := compress (exp (-(z.1*log k))) z.2
  smooth := by unfold compress; fun_prop
  smooth_inv := by unfold compress; fun_prop
  left_inv t _ p := by simp [compress,exp_neg,exp_ne_zero]
  right_inv t _ p := by simp [compress,exp_neg,exp_ne_zero]
  start x := by simp [compress]

private theorem squeeze_end {k : ℝ} (hk : 0 < k) (p : Space) :
    (squeeze hk).forward (1,p) = compress k p := by simp [squeeze,exp_log hk]

private theorem squeeze_inside {k : ℝ} (hk : 0 < k) (h1 : k ≤ 1) {x : Space} (hx : x ∈ interiorSlab)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (squeeze hk).forward (t,x) ∈ interiorSlab := by
  let a := exp (t*log k)
  have pos : 0 < a := exp_pos _
  have le : a ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 (log_nonpos hk.le h1))
  change 0 < 1/2+a*(x.2.2-1/2) ∧ 1/2+a*(x.2.2-1/2) < 1
  constructor <;> nlinarith [mul_pos pos hx.1,mul_pos pos (sub_pos.mpr hx.2)]

private noncomputable def conjugate (J A : SpaceIsotopy) : SpaceIsotopy where
  forward z := A.forward (1,J.forward (z.1,A.backward (1,z.2)))
  backward z := A.forward (1,J.backward (z.1,A.backward (1,z.2)))
  smooth := A.smooth.comp (contDiff_const.prodMk (J.smooth.comp (contDiff_fst.prodMk
    (A.smooth_inv.comp (contDiff_const.prodMk contDiff_snd)))))
  smooth_inv := A.smooth.comp (contDiff_const.prodMk (J.smooth_inv.comp (contDiff_fst.prodMk
    (A.smooth_inv.comp (contDiff_const.prodMk contDiff_snd)))))
  left_inv t ht p := by rw [A.left_inv 1 ⟨zero_le_one,le_rfl⟩,J.left_inv t ht,A.right_inv 1 ⟨zero_le_one,le_rfl⟩]
  right_inv t ht p := by rw [A.left_inv 1 ⟨zero_le_one,le_rfl⟩,J.right_inv t ht,A.right_inv 1 ⟨zero_le_one,le_rfl⟩]
  start p := by rw [J.start,A.right_inv 1 ⟨zero_le_one,le_rfl⟩]

/-- A Euclidean isotopy on a compact set agrees at its endpoint with a slab
isotopy whenever the original and terminal sets lie in the open slab. -/
theorem exists_ambientIsotopy_eqOn (J : SpaceIsotopy) {S : Set Space} (compact : IsCompact S)
    (start : ∀ p ∈ S, p.2.2 ∈ Ioo 0 1) (last : ∀ p ∈ S, (J.forward (1,p)).2.2 ∈ Ioo 0 1) :
    ∃ I : AmbientIsotopy, EqOn I.endpoint (fun p ↦ J.forward (1,p)) S := by
  let z (u : ℝ × Space) := (J.forward u).2.2-1/2
  have hc : Continuous z := J.smooth.continuous.snd.snd.sub continuous_const
  obtain ⟨B,hB,bound⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod compact |>.image hc).isBounded.exists_pos_norm_le
  let k := 1/(4*(B+1))
  have hk : 0 < k := by dsimp [k]; positivity
  have le : k ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let A := squeeze hk
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let f (p : Space) := A.forward (1,p)
  let g (p : Space) := J.forward (1,p)
  have cf : Continuous f := A.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have cg : Continuous g := J.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨I,hI⟩ := localize_track A compact (fun _ ht p hp ↦ squeeze_inside hk le (start p hp) ht)
  obtain ⟨K,hK⟩ := localize_track A (compact.image cg)
    (fun _ ht _ ⟨p,hp,eq⟩ ↦ eq ▸ squeeze_inside hk le (last p hp) ht)
  have eq (t : ℝ) (p : Space) : (conjugate J A).forward (t,f p) = f (J.forward (t,p)) := by
    change A.forward (1,J.forward (t,A.backward (1,A.forward (1,p)))) = _
    rw [A.left_inv 1 ht1]
  obtain ⟨M,hM⟩ := localize_track (conjugate J A) (compact.image cf) (by
    rintro t ht _ ⟨p,hp,rfl⟩
    rw [eq]
    have b := bound _ (mem_image_of_mem z (show (t,p) ∈ Icc 0 1 ×ˢ S from ⟨ht,hp⟩))
    rw [Real.norm_eq_abs,abs_le] at b
    rw [show f (J.forward (t,p)) = _ from squeeze_end hk (J.forward (t,p))]
    change 0 < 1/2 + k*z (t,p) ∧ 1/2 + k*z (t,p) < 1
    dsimp [k]
    constructor <;> field_simp <;> linarith [b.1,b.2])
  refine ⟨(I.trans M).trans K.symm,fun p hp ↦ ?_⟩
  change K.symm.endpoint (M.endpoint (I.endpoint p)) = g p
  rw [show I.endpoint p = f p from hI hp,show M.endpoint (f p) = _ from (hM (mem_image_of_mem f hp)).trans (eq 1 p)]
  have back := K.leftInvOn_endpoint (Ioo_subset_Icc_self (last p hp) : g p ∈ slab)
  change K.symm.endpoint (K.endpoint (g p)) = g p at back
  rwa [hK (mem_image_of_mem g hp)] at back

end Turaev94.KirbyCalculus.SpaceIsotopy
