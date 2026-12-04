/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.VerticalPosition
public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionTransport

/-!
# Compressing a surgery pair with its colored graph

The affine height change acts on every chart with its original parameters.
It transports the seams and transverse orientation field and leaves room for
empty boundary collars.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Set Function
open scoped ContDiff

noncomputable section

private def heightMap {k : ℝ} (hk : 0 < k) (d slope : ℝ) : Space ≃ₜ Space where
  toFun p := (p.1,p.2.1,k * (p.2.2 + slope*p.1) + d)
  invFun p := (p.1,p.2.1,(p.2.2 - d) / k - slope*p.1)
  left_inv p := by simp [hk.ne']
  right_inv p := by simp [mul_div_cancel₀, hk.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def heightLinear (k slope : ℝ) : Space →L[ℝ] Space :=
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  x.prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz).prod
    (k • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz + slope • x)))

private theorem height_deriv {k : ℝ} (hk : 0 < k) (d slope : ℝ) (p : Space) :
    HasFDerivAt (heightMap hk d slope) (heightLinear k slope) p :=
  hasFDerivAt_fst.prodMk (((hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
    ((((hasFDerivAt_snd.comp p hasFDerivAt_snd).add (hasFDerivAt_fst.const_smul slope)).const_smul k).add_const d))

private theorem volume_height (k slope : ℝ) (a b c : Space) :
    orientedVolume (heightLinear k slope a) (heightLinear k slope b) (heightLinear k slope c) =
      k * orientedVolume a b c := by
  have apply (p : Space) : heightLinear k slope p = (p.1,p.2.1,k*(p.2.2+slope*p.1)) := rfl
  simp only [apply,orientedVolume]
  ring

variable {k : ℝ} (hk : 0 < k) (d slope : ℝ)

private def heightPatch (A : SmoothPatch) : SmoothPatch where
  param := heightMap hk d slope ∘ A.param
  smooth := by
    have hf : ContDiff ℝ ∞ (heightMap hk d slope) := by dsimp [heightMap]; fun_prop
    exact hf.comp A.smooth
  immersion u hu := by
    rw [fderiv_comp u (height_deriv hk d slope _).differentiableAt
      (A.smooth.differentiable (by decide) u), (height_deriv hk d slope _).fderiv]
    have inj : Injective (heightLinear k slope) := by
      intro a b h
      have x := congrArg Prod.fst h
      have y := congrArg (fun v : Space ↦ v.2.1) h
      have z := congrArg (fun v : Space ↦ v.2.2) h
      change a.1 = b.1 at x
      change k * (a.2.2 + slope*a.1) = k * (b.2.2 + slope*b.1) at z
      rw [x] at z
      exact Prod.ext x (Prod.ext y (add_right_cancel (mul_left_cancel₀ hk.ne' z)))
    exact inj.comp (A.immersion u hu)

private def heightRect (A : Rectangle) : Rectangle where
  toSmoothPatch := heightPatch hk d slope A.toSmoothPatch
  embedding _ hu _ hv eq := A.embedding hu hv ((heightMap hk d slope).injective eq)

private def heightPieces (S : RibbonSurface 0 0) : RibbonPieces where
  bands := S.bands
  annuli := S.annuli
  coupons := S.coupons
  band b := ⟨heightRect hk d slope (S.band b).toRectangle,(S.band b).start⟩
  coupon q := ⟨heightRect hk d slope (S.coupon q).toRectangle⟩
  annulus a := {
    toSmoothPatch := heightPatch hk d slope (S.annulus a).toSmoothPatch
    increasing := (S.annulus a).increasing
    periodic r hr t := congrArg (heightMap hk d slope) ((S.annulus a).periodic r hr t)
    embedding _ hu _ hv eq := (S.annulus a).embedding hu hv ((heightMap hk d slope).injective eq) }

private theorem heightPieces_support (S : RibbonSurface 0 0) :
    (heightPieces hk d slope S).support = heightMap hk d slope '' S.support := by
  simp only [RibbonPieces.support,image_union,image_iUnion,heightPieces,heightRect,heightPatch,
    SmoothPatch.support,image_image]
  rfl

private def heightSurface (S : RibbonSurface 0 0)
    (middle : ∀ p ∈ S.support, (heightMap hk d slope p).2.2 ∈ Ioo (1/4 : ℝ) (3/4)) :
    RibbonSurface 0 0 := by
  let f := heightMap hk d slope
  let R := heightPieces hk d slope S
  have support : R.support = f '' S.support := heightPieces_support hk d slope S
  have inside (p : Space) (hp : p ∈ R.support) : p.2.2 ∈ Ioo (1/4 : ℝ) (3/4) := by
    obtain ⟨x,hx,rfl⟩ := support ▸ hp
    exact middle _ hx
  have patch (A : SmoothPatch) : (heightPatch hk d slope A).support = f '' A.support :=
    (image_image f A.param unitSquare).symm
  have base (A : SmoothPatch) (e : Base) : (heightPatch hk d slope A).base e = f '' A.base e :=
    (image_image f (fun t ↦ A.param (t,e.coordinate)) (Icc 0 1)).symm
  have disj {A B : SmoothPatch} (h : Disjoint A.support B.support) :
      Disjoint (heightPatch hk d slope A).support (heightPatch hk d slope B).support := by
    rw [patch,patch]
    exact disjoint_image_of_injective f.injective h
  refine {
    toRibbonPieces := R
    arity := S.arity
    ends := S.ends
    interval := S.interval
    ordered := S.ordered
    base_eq := ?_
    disjoint_bands := fun _ _ h ↦ disj (S.disjoint_bands h)
    disjoint_annuli := fun _ _ h ↦ disj (S.disjoint_annuli h)
    disjoint_coupons := fun _ _ h ↦ disj (S.disjoint_coupons h)
    band_annulus := fun b a ↦ disj (S.band_annulus b a)
    coupon_annulus := fun q a ↦ disj (S.coupon_annulus q a)
    band_coupon := ?_
    in_slab := fun p hp ↦ by obtain ⟨lo,hi⟩ := inside p hp; exact ⟨by linarith,by linarith⟩
    smooth_seams := ?_
    orientation := ?_
    collars := ?_ }
  · intro b e
    change Fin S.bands at b
    refine (base (S.band b).toSmoothPatch e).trans ?_
    split
    next i _ => exact i.elim0
    next i _ => exact i.elim0
    next q side i he =>
      change Fin S.coupons at q
      change S.ends (b,e) = Port.coupon q side i at he
      have hb := S.base_eq b e
      rw [he] at hb
      exact (congrArg (f '' ·) hb).trans (image_image f (fun t ↦ (S.coupon q).param (t,side.coordinate)) _)
  · intro b q p
    change p ∈ (heightPatch hk d slope _).support ∩ (heightPatch hk d slope _).support ↔
      ∃ e side i, S.ends (b,e) = .coupon q side i ∧ p ∈ (heightPatch hk d slope _).base e
    simp only [patch,base,← image_inter f.injective]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨e,side,i,he,hb⟩ := (S.band_coupon b q x).1 hx
      exact ⟨e,side,i,he,mem_image_of_mem _ hb⟩
    · rintro ⟨e,side,i,he,x,hx,rfl⟩
      exact mem_image_of_mem _ ((S.band_coupon b q x).2 ⟨e,side,i,he,hx⟩)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := support ▸ hp
    obtain ⟨U,g,hU,hxU,hg,dg,zero⟩ := S.smooth_seams x hx
    have hg' : ContDiff ℝ ∞ f.symm := by dsimp [f,heightMap]; fun_prop
    refine ⟨f.symm ⁻¹' U,g ∘ f.symm,hU.preimage f.symm.continuous,
      by simpa only [mem_preimage,f.symm_apply_apply] using hxU,hg.comp hg',?_,?_⟩
    · intro h
      have eq : (g ∘ f.symm) ∘ f = g := funext fun y ↦ congrArg g (f.symm_apply_apply y)
      apply dg
      rw [← eq,fderiv_comp x ((hg.comp hg').differentiable (by decide) _)
        (height_deriv hk d slope x).differentiableAt,h,ContinuousLinearMap.zero_comp]
    · rintro y ⟨hy,hs⟩
      obtain ⟨z,hz,rfl⟩ := support ▸ hs
      apply zero
      exact ⟨hy,by simpa only [f.symm_apply_apply] using hz⟩
  · obtain ⟨v,hv,vb,va,vc,_⟩ := S.orientation
    let w (p : Space) := heightLinear k slope (v (f.symm p))
    have back : MapsTo f.symm R.support S.support := by
      rintro _ hp
      obtain ⟨p,hp,rfl⟩ := support ▸ hp
      rwa [f.symm_apply_apply]
    have pos (A : SmoothPatch) (hA : A.positivelyOriented v) :
        (heightPatch hk d slope A).positivelyOriented w := by
      intro u hu
      have D := fderiv_comp u (height_deriv hk d slope (A.param u)).differentiableAt
        (A.smooth.differentiable (by decide) u)
      change 0 < orientedVolume (fderiv ℝ (f ∘ A.param) u _) (fderiv ℝ (f ∘ A.param) u _)
        (heightLinear k slope (v (f.symm (f (A.param u)))))
      rw [D,(height_deriv hk d slope _).fderiv,f.symm_apply_apply]
      exact (volume_height k ..) ▸ mul_pos hk (hA u hu)
    refine ⟨w,(heightLinear k slope).continuous.comp_continuousOn (hv.comp f.symm.continuous.continuousOn back),
      fun i ↦ pos _ (vb i),fun i ↦ pos _ (va i),fun i ↦ pos _ (vc i),fun p hp he ↦ ?_⟩
    obtain ⟨lo,hi⟩ := inside p hp
    rcases he with he | he <;> linarith
  · refine ⟨1/4,by norm_num,by norm_num,fun p hz ↦ ⟨fun hp ↦ ?_,fun ⟨i,_⟩ ↦ i.elim0⟩,
      fun p hz ↦ ⟨fun hp ↦ ?_,fun ⟨i,_⟩ ↦ i.elim0⟩⟩
    · exact (not_lt_of_ge hz.2 (inside p hp).1).elim
    · obtain ⟨_,hi⟩ := inside p hp
      linarith [hz.1]

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ}

/-- Realize the compressed pair with the original chart parameters and colors. -/
theorem SurgeryPair.exists_pair_in_middle_slab (P : SurgeryPair C m) (slope : ℝ) :
    ∃ (k : ℝ) (hk : 0 < k) (Q : SurgeryPair C m),
      Q.link = P.link.rescaleHeight hk (1/2) slope ∧
      Nonempty (ColoredReplacement
        (fun p q ↦ q = (SpaceIsotopy.verticalAffine hk (1/2) slope).forward (1,p)) P.graph Q.graph) ∧
      ∀ p ∈ range Q.link.lifted ∪ Q.graph.surface.support, p.2.2 ∈ Ioo (1/4 : ℝ) (3/4) := by
  obtain ⟨k,hk,hm⟩ := P.exists_vertical_compression slope
  let f := heightMap hk (1/2) slope
  have middle (p) (hp : p ∈ range P.link.lifted ∪ P.graph.surface.support) :
      (f p).2.2 ∈ Ioo (1/4 : ℝ) (3/4) := by
    change k * (p.2.2 + slope*p.1) + 1/2 ∈ _
    simpa only [SpaceIsotopy.verticalAffine_endpoint] using hm p hp
  let G : ColoredRibbonSurface C [] [] := {
    surface := heightSurface hk (1/2) slope P.graph.surface (fun p h ↦ middle p (.inr h))
    bandColor := P.graph.bandColor
    annulusColor := P.graph.annulusColor
    input_colors i := i.elim0
    output_colors i := i.elim0
    couponColor := P.graph.couponColor }
  let L := P.link.rescaleHeight hk (1/2) slope
  have link : range L.lifted = f '' range P.link.lifted := Set.range_comp f P.link.lifted
  have graph : G.surface.support = f '' P.graph.surface.support := heightPieces_support ..
  let Q : SurgeryPair C m := ⟨L,G,by rw [link,graph]; exact disjoint_image_of_injective f.injective P.disjoint⟩
  have tr : ColoredReplacement (fun p q ↦ q = f p) P.graph G := {
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_patch := fun _ _ _ ↦ rfl
    band_direction := fun _ ↦ rfl
    band_color := fun _ ↦ rfl
    annulus_patch := fun _ _ _ ↦ rfl
    annulus_direction := fun _ ↦ rfl
    annulus_color := fun _ ↦ rfl
    coupon_patch := fun _ _ _ ↦ rfl
    coupon_boundary := fun _ e ↦ by cases e <;> rfl
    coupon_color := fun _ ↦ HEq.rfl }
  refine ⟨k,hk,Q,rfl,⟨?_⟩,?_⟩
  · simp only [SpaceIsotopy.verticalAffine_endpoint]
    exact tr
  · intro p hp
    change p ∈ range L.lifted ∪ G.surface.support at hp
    rw [link,graph,← image_union] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    exact middle x hx

end
end Turaev94.KirbyCalculus
