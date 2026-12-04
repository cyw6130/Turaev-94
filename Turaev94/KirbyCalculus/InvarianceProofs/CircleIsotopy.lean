/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.CurledCircle
public import Turaev94.KirbyCalculus.InvarianceProofs.LinkNeighborhoods
public import Turaev94.KirbyCalculus.InvarianceProofs.BlackboardWrithe

/-!
# Curling a separated Kirby circle in the complement of a surgery pair

Rotate horizontal sections about the vertical axis through the disk center.
The rotation angle depends smoothly on height and squared distance to the
center. Both quantities are invariant under rotation, so negating the angle
gives the smooth inverse for every time. Compactness leaves room for the
rotation to become stationary before reaching any part of the old pair.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.SurgeryPair.SeparatedDisk

open CategoryTheory RibbonGraphs Real Set
open scoped ContDiff

noncomputable section

private def radiusSq (c : ℂ) (p : Space) : ℝ :=
  (p.1 - c.re) ^ 2 + p.2.1 ^ 2 + (p.2.2 - c.im) ^ 2

private def rotate (c : ℂ) (a : ℝ) (p : Space) : Space :=
  (c.re + ((p.1 - c.re) * cos a - p.2.1 * sin a),
   (p.1 - c.re) * sin a + p.2.1 * cos a, p.2.2)

private theorem rotate_zero (c : ℂ) (p : Space) : rotate c 0 p = p := by
  simp [rotate]

private theorem rotate_neg (c : ℂ) (a : ℝ) (p : Space) : rotate c (-a) (rotate c a p) = p := by
  dsimp [rotate]
  rw [cos_neg, sin_neg]
  ext <;> ring_nf <;> nlinarith [cos_sq_add_sin_sq a,
    congrArg ((p.1 - c.re) * ·) (cos_sq_add_sin_sq a),
    congrArg (p.2.1 * ·) (cos_sq_add_sin_sq a)]

private theorem radiusSq_rotate (c : ℂ) (a : ℝ) (p : Space) :
    radiusSq c (rotate c a p) = radiusSq c p := by
  unfold radiusSq rotate
  dsimp
  rw [add_sub_cancel_left]
  linear_combination ((p.1 - c.re) ^ 2 + p.2.1 ^ 2) * cos_sq_add_sin_sq a

private def rotateBy (c : ℂ) (f : ℝ × ℝ → ℝ) (u : ℝ × Space) : Space :=
  rotate c (u.1 * f (radiusSq c u.2, u.2.2.2)) u.2

private theorem smooth_rotateBy (c : ℂ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (rotateBy c f) := by
  unfold rotateBy rotate radiusSq
  fun_prop

private def rotation (c : ℂ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : SpaceIsotopy where
  forward := rotateBy c f
  backward := rotateBy c (-f)
  smooth := smooth_rotateBy c hf
  smooth_inv := smooth_rotateBy c hf.neg
  left_inv t _ p := by
    simp only [rotateBy, Pi.neg_apply, radiusSq_rotate, mul_neg]
    exact rotate_neg c _ _
  right_inv t _ p := by
    simp only [rotateBy, Pi.neg_apply, radiusSq_rotate, mul_neg]
    change rotate c (t * f (radiusSq c p, p.2.2)) (rotate c (-(t * f (radiusSq c p, p.2.2))) p) = p
    simpa only [neg_neg] using rotate_neg c (-(t * f (radiusSq c p, p.2.2))) p
  start p := by simp [rotateBy, rotate_zero]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} (disk : P.SeparatedDisk)

private theorem exists_margin :
    ∃ b > disk.radius ^ 2, ∀ p ∈ (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support,
      b ≤ radiusSq disk.center p := by
  let S := (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support
  by_cases h : S.Nonempty
  · have compact : IsCompact S :=
      (isCompact_iUnion P.link.isCompact_range_curve).union P.graph.surface.isCompact
    have cont : Continuous (radiusSq disk.center) := by unfold radiusSq; fun_prop
    obtain ⟨p,hp,minimal⟩ := compact.exists_isMinOn h cont.continuousOn
    have outside : disk.radius < dist (⟨p.1,p.2.2⟩ : ℂ) disk.center := by
      rcases hp with hp | hp
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        obtain ⟨a,ha⟩ := P.link.range_curve_subset_range_lifted i hi
        exact ha ▸ disk.outside_link a
      · exact disk.outside_graph _ hp
    have sq := sq_lt_sq' (by linarith [disk.positive] : -dist (⟨p.1,p.2.2⟩ : ℂ) disk.center < disk.radius) outside
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply] at sq
    change disk.radius ^ 2 < (p.1 - disk.center.re) * (p.1 - disk.center.re) +
      (p.2.2 - disk.center.im) * (p.2.2 - disk.center.im) at sq
    exact ⟨_, by unfold radiusSq; nlinarith [sq_nonneg p.2.1], minimal⟩
  · exact ⟨disk.radius ^ 2 + 1, lt_add_one _, fun _ hp ↦ (h ⟨_,hp⟩).elim⟩

private def profile (s : KirbySign) (c : ℂ) (r b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (s.framing : ℝ) * (π / 2 - (p.2 - c.im) / r) *
    smoothTransition ((b - p.1) / (b - r ^ 2))

private theorem smooth_profile (s : KirbySign) (c : ℂ) (r b : ℝ) :
    ContDiff ℝ ∞ (profile s c r b) := by
  unfold profile
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
    (s.framing : ℝ) * (π / 2 - (p.2 - c.im) / r))).mul
    (smoothTransition.contDiff.comp (by fun_prop))

/-- A simultaneous ambient isotopy from the inserted round core to its signed,
one-crossing diagram. Every point of every old component and graph piece is
stationary throughout the motion. -/
theorem exists_isotopy_curledUnknot (s : KirbySign) :
    ∃ I : SpaceIsotopy,
      (∀ t p, p ∈ (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support →
        I.forward (t,p) = p) ∧
      ∀ θ, I.forward (1, (P.insertKirbyCircle disk s).link.curve 0 θ) =
        (s.curledUnknot disk.center disk.radius disk.positive).curve 0 θ := by
  obtain ⟨b,hb,hold⟩ := disk.exists_margin
  let c := disk.center
  let r := disk.radius
  have hr : 0 < r := disk.positive
  have gap : 0 < b - r ^ 2 := sub_pos.mpr hb
  refine ⟨rotation c (profile s c r b) (smooth_profile ..), ?_, ?_⟩
  · intro t p hp
    have ht := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hold p hp)) gap.le)
    simp [rotation, rotateBy, profile, ht, c, r, rotate_zero]
  · intro θ
    have he := circleMap_sub_center c r θ
    have hx : (circleMap c r θ).re - c.re = r * cos θ :=
      (congrArg Complex.re he).trans (circleMap_zero_re r θ)
    have hz : (circleMap c r θ).im - c.im = r * sin θ :=
      (congrArg Complex.im he).trans (circleMap_zero_im r θ)
    let p : Space := ((circleMap c r θ).re, 0, (circleMap c r θ).im)
    have dist : radiusSq c p = r ^ 2 := by
      simp only [radiusSq, p, hx, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_pow]
      rw [← mul_add, cos_sq_add_sin_sq, mul_one]
    have core : (P.insertKirbyCircle disk s).link.curve 0 θ = p := by
      change ((circleMap c r θ).re, -(0 : ℝ), (circleMap c r θ).im) = _
      rw [neg_zero]
    rw [core]
    change rotate c (1 * profile s c r b (radiusSq c p, p.2.2)) p = _
    rw [dist]
    have cut := smoothTransition.one_of_one_le (le_refl (1 : ℝ))
    simp only [profile, p, div_self gap.ne', cut, mul_one, one_mul, hz,
      mul_div_cancel_left₀ _ hr.ne']
    change rotate c _ _ = ((KirbySign.curlPlane c r θ).re, -(s.curlDepth r θ), (KirbySign.curlPlane c r θ).im)
    cases s <;> ext <;>
      simp [rotate, KirbySign.curlPlane, KirbySign.curlDepth, KirbySign.framing,
        cos_sub, sin_sub, hx] <;> linarith

/-- A blackboard thickening of the moved core in the complement of the original pair.
Any complete drawing containing this annular chart reads precisely the inserted framing. -/
theorem exists_blackboard_annulus_curledUnknot (s : KirbySign) :
    ∃ (I : SpaceIsotopy) (A : Annulus),
      (∀ t p, p ∈ (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support →
        I.forward (t,p) = p) ∧
      Disjoint A.support ((⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support) ∧
      A.IsBlackboard ∧ (∀ θ, directedCircle A θ =
        I.forward (1, (P.insertKirbyCircle disk s).link.curve 0 θ)) ∧
      ∀ (G : ColoredRibbonSurface C [] []) (D : StandardProjection G) (d : D.SlicedProjection)
        (a : Fin G.surface.annuli), G.surface.annulus a = A → annulusWrithe d a = s.framing := by
  let old := (⋃ i, range (P.link.curve i)) ∪ P.graph.surface.support
  have compact : IsCompact old :=
    (isCompact_iUnion P.link.isCompact_range_curve).union P.graph.surface.isCompact
  let L := s.curledUnknot disk.center disk.radius disk.positive
  obtain ⟨I,hfix,hcore⟩ := disk.exists_isotopy_curledUnknot s
  have outside : range (L.curve 0) ⊆ oldᶜ := by
    rintro _ ⟨θ,rfl⟩ hp
    let p := (P.insertKirbyCircle disk s).link.curve 0 θ
    have he := (hcore θ).trans (hfix 1 _ hp).symm
    have he' : p = L.curve 0 θ := by
      calc p = I.backward (1,I.forward (1,p)) := (I.left_inv 1 ⟨zero_le_one, le_rfl⟩ p).symm
           _ = L.curve 0 θ := he ▸ I.left_inv 1 ⟨zero_le_one, le_rfl⟩ _
    have hround : (⟨p.1,p.2.2⟩ : ℂ) = circleMap disk.center disk.radius θ := rfl
    have hd := Metric.mem_sphere.mp (circleMap_mem_sphere disk.center disk.positive.le θ)
    rw [← he'] at hp
    have hlt : disk.radius < dist (⟨p.1,p.2.2⟩ : ℂ) disk.center := by
      rcases hp with hp | hp
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
        obtain ⟨a,ha⟩ := P.link.range_curve_subset_range_lifted i hi
        exact ha ▸ disk.outside_link a
      · exact disk.outside_graph _ hp
    exact hlt.ne (hround ▸ hd).symm
  obtain ⟨A,ε,_,_,hsub,hparam,hdir,hboard⟩ := L.exists_annulus 0 0 oldᶜ
    compact.isClosed.isOpen_compl outside
  refine ⟨I,A,hfix,disjoint_compl_left.mono_left hsub,hboard rfl,
    fun θ ↦ (hdir θ).trans (hcore θ).symm, ?_⟩
  intro G D d a ha
  rw [annulusWrithe_eq_writhe_of_core a L 0 _ d, KirbySign.writhe_curledUnknot]
  intro t
  rw [ha, hparam]
  simp only [sub_self, mul_zero, LinkProjection.ribbonStrip, zero_smul, add_zero]

end
end Turaev94.KirbyCalculus.SurgeryPair.SeparatedDisk
