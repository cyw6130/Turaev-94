/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionTransport
public import Turaev94.KirbyCalculus.InvarianceProofs.CircleIsotopy
public import Turaev94.KirbyCalculus.InvarianceProofs.CurledSlicing
public import Turaev94.KirbyCalculus.InvarianceProofs.EmptyLink
public import Turaev94.KirbyCalculus.InvarianceProofs.Descent
public import Turaev94.KirbyCalculus.InvarianceProofs.Stabilization
import Turaev94.Providers.RibbonWordEvaluation

/-!
# A complete surgery projection of the signed unknot

A translation and positive dilation put the input disk into the interior of
the slab. Curling its circle there realizes the two integer framings. The
blackboard thickening has a complete drawing with three events.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory Real Set RibbonGraphs StandardProjection
open scoped ContDiff

noncomputable section

namespace SurgeryPair.SeparatedDisk

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private def modelDisk : (SurgeryPair.sphere C).SeparatedDisk where
  center := ⟨0,1/2⟩
  radius := 1/4
  positive := by norm_num
  outside_link a := a.1.elim0
  outside_graph p hp := by
    obtain ⟨i,_⟩ := ((mem_verticalPieces _ p).mp hp).1
    exact i.elim0

private def moveDisk (c : ℂ) (k : ℝ) : SpaceIsotopy where
  forward u := let w := exp (u.1 * k)
               (w * (u.2.1 - u.1*c.re), w * u.2.2.1, w * (u.2.2.2 - u.1*c.im) + u.1/2)
  backward u := let w := exp (u.1 * k)
                (u.2.1 / w + u.1*c.re, u.2.2.1 / w, (u.2.2.2 - u.1/2) / w + u.1*c.im)
  smooth := by fun_prop
  smooth_inv := by dsimp; fun_prop (disch := first | exact fun _ ↦ exp_ne_zero _ | norm_num)
  left_inv t _ p := by dsimp; ext <;> field_simp <;> ring
  right_inv t _ p := by dsimp; ext <;> field_simp <;> ring
  start p := by simp

private theorem inserted_core (disk : (SurgeryPair.sphere C).SeparatedDisk) (s : KirbySign) (θ : ℝ) :
    ((SurgeryPair.sphere C).insertKirbyCircle disk s).link.curve 0 θ =
      (disk.center.re + disk.radius*cos θ,0,disk.center.im + disk.radius*sin θ) := by
  have he := circleMap_sub_center disk.center disk.radius θ
  have hx := (congrArg Complex.re he).trans (circleMap_zero_re disk.radius θ)
  have hz := (congrArg Complex.im he).trans (circleMap_zero_im disk.radius θ)
  change (circleMap disk.center disk.radius θ).re - disk.center.re = _ at hx
  change (circleMap disk.center disk.radius θ).im - disk.center.im = _ at hz
  change ((circleMap disk.center disk.radius θ).re,-(0 : ℝ),(circleMap disk.center disk.radius θ).im) = _
  ext <;> dsimp <;> linarith

/-- Every positive or negative stabilization of the empty pair has a colored
surgery projection, including when its original disk lies outside the slab. -/
theorem exists_projection_insertKirbyCircle_sphere (disk : (SurgeryPair.sphere C).SeparatedDisk)
    (s : KirbySign) (color : Fin 1 → C) :
    ∃ p : ColoredSurgeryProjection ((SurgeryPair.sphere C).insertKirbyCircle disk s) color,
      WordEquiv true p.sliced.readWord (s.curledCircleWord (color 0)) := by
  let B := modelDisk (C := C)
  let L := s.curledUnknot B.center B.radius B.positive
  let U := {p : Space | p.2.2 ∈ Ioo (0 : ℝ) 1}
  have hu : range (L.curve 0) ⊆ U := by
    rintro _ ⟨θ,rfl⟩
    change 0 < 1/2 + 1/4 * sin θ ∧ 1/2 + 1/4 * sin θ < 1
    constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]
  obtain ⟨A,ε,_,ha,hs,hparam,hdir,hbb⟩ := L.exists_annulus 0 0 U
    (isOpen_Ioo.preimage continuous_snd.snd) hu
  have core (t : ℝ) : A.param (t,1/2) = L.curve 0 (2*π*t) := by
    rw [hparam]
    simp only [sub_self, mul_zero, LinkProjection.ribbonStrip, zero_smul, add_zero]
  let G := A.singleGraph (hbb rfl) hs (color 0)
  obtain ⟨d,hd⟩ := KirbySign.exists_slicing_curledUnknot (hbb rfl) hs (color 0) s B.center B.radius B.positive core ha
  obtain ⟨J,_,hj⟩ := B.exists_isotopy_curledUnknot s
  let I := moveDisk disk.center (log ((1/4) / disk.radius))
  have moved (θ : ℝ) : I.forward (1,((SurgeryPair.sphere C).insertKirbyCircle disk s).link.curve 0 θ) =
      ((SurgeryPair.sphere C).insertKirbyCircle B s).link.curve 0 θ := by
    rw [inserted_core, inserted_core]
    dsimp [I,moveDisk,B,modelDisk]
    simp only [one_mul, exp_log (div_pos (by norm_num : (0 : ℝ) < 1/4) disk.positive)]
    ext <;> dsimp <;> field_simp [disk.positive.ne'] <;> ring
  let E := (SurgeryPair.sphere C).graph
  have tr : ColoredReplacement (fun p q ↦ q = (I.trans J).forward (1,p)) E E := {
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_patch b := b.elim0
    band_direction b := b.elim0
    band_color b := b.elim0
    annulus_patch a := a.elim0
    annulus_direction a := a.elim0
    annulus_color a := a.elim0
    coupon_patch q := q.elim0
    coupon_boundary q := q.elim0
    coupon_color q := q.elim0 }
  let pieces : AdjoinedAnnuli E G 1 := {
    bands := Equiv.refl _
    coupons := Equiv.refl _
    annuli := Equiv.emptySum (Fin 0) (Fin 1)
    band_eq b := b.elim0
    band_color b := b.elim0
    coupon_eq q := q.elim0
    coupon_ports q := q.elim0
    coupon_boundary q := q.elim0
    coupon_color q := q.elim0
    annulus_eq a := a.elim0
    annulus_color a := a.elim0 }
  refine ⟨{
    whole := G
    drawing := _
    sliced := d
    ambient := I.trans J
    image := E
    transport := tr
    retained := E
    match_retained := ColoredMatching.refl _
    pieces := pieces
    reparam := fun _ ↦ ⟨id,contDiff_id,fun θ ↦ by simp,fun _ ↦ rfl⟩
    matches_core := ?_
    matches_framing := ?_
    matches_color := ?_ },hd⟩
  · intro i θ
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact (hdir θ).trans ((congrArg (fun p ↦ J.forward (1,p)) (moved θ)).trans (hj θ)).symm
  · intro i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    exact (annulusWrithe_eq_writhe_of_core (G := G) (0 : Fin 1) L 0 core d).trans
      (KirbySign.writhe_curledUnknot ..)
  · intro i
    exact congrArg color (Subsingleton.elim (α := Fin 1) 0 i)

end SurgeryPair.SeparatedDisk

namespace ColoredSurgeryProjection

open MonoidalCategory TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [RigidCategory C]
    [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I]

/-- The sum for the constructed colored projections of the signed unknot is its Gauss sum. -/
theorem exists_kirbySum_insertKirbyCircle_sphere (F : TuraevColors K C I)
    (disk : (SurgeryPair.sphere C).SeparatedDisk) (s : KirbySign) :
    ∃ d : (c : Fin 1 → I) → ColoredSurgeryProjection ((SurgeryPair.sphere C).insertKirbyCircle disk s)
        (F.obj ∘ c), kirbySum F d = F.framedUnknotSum s.framing := by
  choose d hd using fun c : Fin 1 → I ↦ disk.exists_projection_insertKirbyCircle_sphere s (F.obj ∘ c)
  let p (c : Fin 0 → I) := sphere (F.obj ∘ c)
  refine ⟨d,?_⟩
  have val (i : I) (c : Fin 0 → I) : (d (Fin.cons i c)).value F =
      (((F.twistUnit i ^ s.framing : Kˣ) : K) * F.colorDim i) * (p c).value F := by
    rw [value_sphere,mul_one]
    apply F.unitSchur.injective
    rw [algebraMap_value]
    exact (congrArg End.of ((Providers.RibbonWordEvaluation.result (hd (Fin.cons i c))).trans
      (s.evalWord_curledCircleWord (F.obj i)))).trans (s.evalWord_circleWord_obj F i)
  simpa only [kirbySum_sphere,mul_one] using kirbySum_eq_framedUnknotSum_mul F s p d val

/-- For every position and either framing of the inserted circle, the constructed
family gives the normalized value of the empty pair. -/
theorem exists_normalizedKirbySum_insertKirbyCircle_sphere [DecidableEq I] (F : ModularCategory K C I)
    (rank : F.RankChoice) (D Δ : Kˣ) (hD : D.val = rank.D) (hΔ : Δ.val = F.anomaly)
    (disk : (SurgeryPair.sphere C).SeparatedDisk) (s : KirbySign) :
    ∃ d : (c : Fin 1 → I) → ColoredSurgeryProjection ((SurgeryPair.sphere C).insertKirbyCircle disk s)
        (F.obj ∘ c), ∀ p : (c : Fin 0 → I) → ColoredSurgeryProjection (SurgeryPair.sphere C) (F.obj ∘ c),
      normalizedKirbySum F.toTuraevColors D Δ d = normalizedKirbySum F.toTuraevColors D Δ p := by
  obtain ⟨d,hd⟩ := exists_kirbySum_insertKirbyCircle_sphere F.toTuraevColors disk s
  refine ⟨d,fun p ↦ ?_⟩
  unfold normalizedKirbySum
  rw [hd,kirbySum_sphere,mul_one]
  exact F.normalization_insertKirbyCircle rank (SurgeryPair.sphere C) disk s D Δ hD hΔ

end ColoredSurgeryProjection

end
end Turaev94.KirbyCalculus
