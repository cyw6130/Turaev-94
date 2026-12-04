/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.KirbyCircleProjection
import Turaev94.KirbyCalculus.MovesProofs.LateralAnnuli
import Turaev94.KirbyCalculus.MovesProofs.LateralWrithe
import Turaev94.KirbyCalculus.MovesProofs.SeparatedCircle
import Turaev94.KirbyCalculus.MovesProofs.SeparatedSlicing
import Turaev94.KirbyCalculus.InvarianceProofs.ClosedGraphTransport

/-!
# Surgery projections before and after stabilization

Given any sliced projection before insertion, the inserted pair has a
projection reading the tensor of the signed curl and the original word.
All old angular reparametrizations and absolute framings are preserved.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set StandardProjection
open scoped ContDiff

private def SpaceIsotopy.shear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : SpaceIsotopy where
  forward p := (p.2.1 + p.1 * f p.2.2.2,p.2.2)
  backward p := (p.2.1 - p.1 * f p.2.2.2,p.2.2)
  smooth := (contDiff_snd.fst.add (contDiff_fst.mul (hf.comp contDiff_snd.snd.snd))).prodMk contDiff_snd.snd
  smooth_inv := (contDiff_snd.fst.sub (contDiff_fst.mul (hf.comp contDiff_snd.snd.snd))).prodMk contDiff_snd.snd
  left_inv _ _ _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ _ _ := Prod.ext (sub_add_cancel ..) rfl
  start _ := Prod.ext (by simp) rfl

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private def ColoredReplacement.ofEqOn {G H : ColoredRibbonSurface C [] []} {f g : Space → Space}
    (h : ColoredReplacement (fun x y ↦ y = f x) G H) (eq : EqOn f g G.surface.support) :
    ColoredReplacement (fun x y ↦ y = g x) G H := {
  h with
  band_patch := fun i u hu ↦ (h.band_patch i u hu).trans (eq (G.surface.band_subset i ⟨u,hu,rfl⟩))
  annulus_patch := fun i u hu ↦ (h.annulus_patch i u hu).trans (eq (G.surface.annulus_subset i ⟨u,hu,rfl⟩))
  coupon_patch := fun i u hu ↦ (h.coupon_patch i u hu).trans (eq (G.surface.coupon_subset i ⟨u,hu,rfl⟩)) }

namespace ColoredSurgeryProjection

/-- An actual colored projection of the stabilized pair displaying the inserted
component as a tensor factor, for either sign and any original drawing. -/
theorem exists_projection_insertKirbyCircle {m : ℕ} {P : SurgeryPair C m} {color : Fin m → C}
    (p : ColoredSurgeryProjection P color) (disk : P.SeparatedDisk) (s : KirbySign) (X : C) :
    ∃ q : ColoredSurgeryProjection (P.insertKirbyCircle disk s) (Fin.cons X color),
      WordEquiv true q.sliced.readWord ((s.curledCircleWord X).tensor p.sliced.readWord) := by
  obtain ⟨v,lower⟩ := p.whole.surface.isCompact.bddBelow_image (f := (Prod.fst : Space → ℝ))
    continuous_fst.continuousOn
  obtain ⟨a,ha,low⟩ := p.whole.surface.isCompact.exists_forall_le' (f := (fun x : Space ↦ x.2.2))
    continuous_snd.snd.continuousOn (fun x hx ↦ (p.whole.surface.height_mem_Ioo_of_closed hx).1)
  let b := min a 1
  obtain ⟨A,bb,inside,D,d,J,left,word,framing,core,old⟩ :=
    p.exists_sliced_circle_left disk s X (v-1) (b := b) (lt_min ha zero_lt_one) (min_le_right ..)
  let G := A.singleGraph bb inside X
  have l (x : Space) (hx : x ∈ G.surface.support) : x.1 < v-1 ∧ x.2.2 < b :=
    left x (A.pieces_support ▸ hx)
  have r (x : Space) (hx : x ∈ p.whole.surface.support) : v-1+1 ≤ x.1 ∧ b ≤ x.2.2 := by
    rw [sub_add_cancel]
    exact ⟨lower (mem_image_of_mem Prod.fst hx),(min_le_left ..).trans (low x hx)⟩
  obtain ⟨K,T,E,n,same,hn⟩ := exists_sliced_common_placement d p.sliced l r
  obtain ⟨δ,hδ,bottom,top⟩ := T.placement.collars
  have h₀ : T.placement.rightShift 0 = 0 := by simpa only [List.length_nil,Nat.cast_zero] using (bottom 0 ⟨le_rfl,hδ.le⟩).2
  have h₁ : T.placement.rightShift 1 = 0 := by simpa only [List.length_nil,Nat.cast_zero] using (top 1 ⟨by linarith,le_rfl⟩).2
  let shift := SpaceIsotopy.shear T.placement.right_smooth
  have sh (x : Space) : shift.forward (1,x) = lateralShift T.placement.rightShift x :=
    Prod.ext (by dsimp [shift,SpaceIsotopy.shear,lateralShift]; rw [one_mul]) rfl
  obtain ⟨R,parts,⟨matchR⟩,zero,succ⟩ := p.pieces.exists_of_singleGraph_juxtaposition A bb inside X T h₀ h₁
  let M := p.match_retained.trans matchR
  obtain ⟨image,⟨tr⟩,⟨matched⟩⟩ := M.exists_image_of_eqOn shift (fun x _ ↦
    (sh x).trans (congrFun (AmbientIsotopy.endpoint_ofLateralShift T.placement.right_smooth h₀ h₁).symm x))
  have transport := p.transport.ofEqOn (g := fun x ↦ J.forward (1,x)) (fun _ hx ↦ (old (.inr hx)).symm)
  let idAngle : AngularReparametrization := ⟨id,contDiff_id,fun _ ↦ by simp,fun _ ↦ rfl⟩
  refine ⟨{
    whole := K, drawing := E, sliced := n, ambient := J.trans shift, image := image,
    transport := transport.compMap tr, retained := R, match_retained := matched, pieces := parts,
    reparam := Fin.cons idAngle p.reparam, matches_core := ?_, matches_framing := ?_, matches_color := ?_},
    hn.allow_coupons.trans (.tensor word (.refl _))⟩
  · intro i θ
    cases i using Fin.cases with
    | zero =>
      change directedCircle (K.surface.annulus (parts.annuli (.inr 0))) θ =
        shift.forward (1,J.forward (1,(P.insertKirbyCircle disk s).link.curve 0 θ))
      rw [zero,sh,← core]
      exact (directedCircle_lateralInclusion T.left (0 : Fin 1) θ).trans
        (congrArg (fun f ↦ lateralShift f (directedCircle A θ)) same)
    | succ i =>
      change directedCircle (K.surface.annulus (parts.annuli (.inr i.succ))) ((p.reparam i).angle θ) =
        shift.forward (1,J.forward (1,P.link.curve i θ))
      rw [succ,sh]
      exact (directedCircle_lateralInclusion T.right _ _).trans (congrArg (lateralShift _)
        ((p.matches_core i θ).trans (old (.inl (mem_iUnion.mpr ⟨i,θ,rfl⟩))).symm))
  · intro i
    cases i using Fin.cases with
    | zero => rw [zero]
              exact (annulusWrithe_lateralInclusion T.left T.placement.left_smooth d n (0 : Fin 1)).trans framing
    | succ i => rw [succ]
                exact (annulusWrithe_lateralInclusion T.right T.placement.right_smooth p.sliced n _).trans (p.matches_framing i)
  · intro i
    cases i using Fin.cases with
    | zero => rw [zero]; exact T.left.annulus_color (0 : Fin 1)
    | succ i => rw [succ]; exact (T.right.annulus_color _).trans (p.matches_color i)

end ColoredSurgeryProjection
end Turaev94.KirbyCalculus
