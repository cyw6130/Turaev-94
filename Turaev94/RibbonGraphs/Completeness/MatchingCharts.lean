/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.IsotopyPieces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Endpoint coordinates of matched bands and coupons

Compactness and injectivity give the change of chart on the whole closed square.
The rank-two spatial derivative gives local smooth inverses at its edges and
corners as well as its interior. A matching transports the marked bases under
this change of chart.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped ContDiff Topology

noncomputable section

private theorem image_oriented {I : AmbientIsotopy} {P Q : SmoothPatch}
    {v w : Space → Space} (hv : P.positivelyOriented v) (hw : Q.positivelyOriented w)
    (h : I.tangentEndpoint '' P.orientedSupport = Q.orientedSupport) :
    I.endpoint '' P.support = Q.support := by
  have proj (R : SmoothPatch) (f : Space → Space) (hf : R.positivelyOriented f) :
      Prod.fst '' R.orientedSupport = R.support := by
    ext q
    constructor
    · rintro ⟨⟨_,_⟩, ⟨x,hx,rfl,_⟩, rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(_, f _), ⟨x,hx,rfl,hf x hx⟩,rfl⟩
  rw [← proj P v hv, ← proj Q w hw, ← h, image_image, image_image]
  rfl

private def chartHomeomorph (P : Rectangle) : unitSquare ≃ₜ P.support := by
  let f (x : unitSquare) : P.support := ⟨P.param x.val, ⟨x.val,x.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e; exact Subtype.ext (P.embedding x.property y.property (congrArg Subtype.val e))
    · rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x,hx⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous e := (P.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  exact hc.homeoOfEquivCompactToT2

private theorem exists_smooth_local_inverse (P : Rectangle) (p : unitSquare) :
    ∃ f : Space → ℝ × ℝ, ContDiffAt ℝ ∞ f (P.param p.val) ∧
      ∀ᶠ y in 𝓝 p.val, f (P.param y) = y := by
  let D := fderiv ℝ P.param p.val
  obtain ⟨A, hA⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (P.immersion p p.property))
  let L := LinearMap.toContinuousLinearMap A
  let F := L ∘ P.param
  have hf : ContDiff ℝ ∞ F := L.contDiff.comp P.smooth
  have der : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : _ →L[ℝ] _) p.val := by
    have h := (L.hasFDerivAt.comp p.val (P.smooth.differentiable (by decide) p.val).hasFDerivAt)
    convert h using 1
    exact ContinuousLinearMap.ext (fun x ↦ (DFunLike.congr_fun hA x).symm)
  have reg := hf.contDiffAt (x := p.val)
  let g := reg.localInverse der (by decide)
  have hg : ContDiffAt ℝ ∞ g (F p.val) := reg.to_localInverse der (by decide)
  exact ⟨g ∘ L, hg.comp (P.param p.val) (f := L) L.contDiff.contDiffAt, (reg.hasStrictFDerivAt der (by decide)).eventually_left_inverse⟩

/-- A change of rectangular coordinates is smooth on the closed parameter domain
when it is given locally by a smooth ambient-coordinate formula at every point. -/
def Rectangle.LocallySmoothParameters (φ : unitSquare → unitSquare) : Prop :=
  ∀ x : unitSquare, ∃ f : (ℝ × ℝ) → ℝ × ℝ, ContDiffAt ℝ ∞ f x.val ∧ ∀ᶠ y in 𝓝 x, f y.val = (φ y).val

private theorem smooth_parameters {P Q : Rectangle} {φ : unitSquare ≃ₜ unitSquare}
    (h : ∀ x, Q.param (φ x).val = P.param x.val) : Rectangle.LocallySmoothParameters φ := by
  intro x
  obtain ⟨g, hg, e⟩ := exists_smooth_local_inverse Q (φ x)
  rw [h x] at hg
  have c : Continuous (fun y ↦ (φ y).val) := continuous_subtype_val.comp φ.continuous
  refine ⟨g ∘ P.param, hg.comp _ P.smooth.contDiffAt, ?_⟩
  filter_upwards [c.continuousAt (x := x) e] with y hy
  exact (congrArg g (h y).symm).trans hy

private theorem matched_rectangle (I : AmbientIsotopy) (P Q : Rectangle) (hs : P.support ⊆ slab)
    (he : I.endpoint '' P.support = Q.support) (e : Base ≃ Base)
    (bases : ∀ b, I.endpoint '' P.base b = Q.base (e b)) :
    ∃ φ : unitSquare ≃ₜ unitSquare, (∀ u, Q.param (φ u).val = I.endpoint (P.param u.val)) ∧
      Rectangle.LocallySmoothParameters φ ∧ Rectangle.LocallySmoothParameters φ.symm ∧
      ∀ (b : Base) (x : unitSquare), (φ x).val.2 = (e b).coordinate ↔ x.val.2 = b.coordinate := by
  let R := I.mapRectangle P hs
  have supp : R.support = Q.support := (I.mapPatch_support P.toSmoothPatch hs).trans he
  let φ := ((chartHomeomorph R).trans (Homeomorph.setCongr supp)).trans (chartHomeomorph Q).symm
  have param (u : unitSquare) : Q.param (φ u).val = R.param u.val :=
    congrArg Subtype.val ((chartHomeomorph Q).apply_symm_apply _)
  have onBase (A : Rectangle) (b : Base) (x : unitSquare) : A.param x.val ∈ A.base b ↔ x.val.2 = b.coordinate := by
    constructor
    · rintro ⟨z,hz,eq⟩
      have hz' : (z,b.coordinate) ∈ unitSquare := ⟨hz, by cases b <;> norm_num [Base.coordinate]⟩
      exact (congrArg Prod.snd (A.embedding hz' x.property eq)).symm
    · intro eq
      exact ⟨x.val.1, x.property.1, congrArg A.param (Prod.ext rfl eq.symm)⟩
  refine ⟨φ, param, smooth_parameters param,
    smooth_parameters (P := Q) (Q := R) (φ := φ.symm) (fun x ↦ (param _).symm.trans (by rw [φ.apply_symm_apply])), ?_⟩
  intro b x
  rw [← onBase Q (e b), ← onBase R b, param, show R.base b = Q.base (e b) from (I.mapPatch_base P.toSmoothPatch hs b).trans (bases b)]

namespace ColoredMatching

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t} {I : AmbientIsotopy}

/-- The original matching identifies coupon charts by a smooth change of square
parameters in both directions, carrying each distinguished base to itself. -/
theorem exists_coupon_reparametrization (m : ColoredMatching I G H) (i : Fin G.surface.coupons) :
    ∃ φ : unitSquare ≃ₜ unitSquare,
      (∀ x, (H.surface.coupon (m.coupons i)).param (φ x).val = I.endpoint ((G.surface.coupon i).param x.val)) ∧
      Rectangle.LocallySmoothParameters φ ∧ Rectangle.LocallySmoothParameters φ.symm ∧
      ∀ (b : Base) (x : unitSquare), (φ x).val.2 = b.coordinate ↔ x.val.2 = b.coordinate := by
  obtain ⟨_,_,_,_,g,_⟩ := G.surface.orientation
  obtain ⟨_,_,_,_,h,_⟩ := H.surface.orientation
  exact matched_rectangle I _ _ (fun p hp ↦ G.surface.in_slab p (.inr (mem_iUnion.mpr ⟨i,hp⟩)))
    (image_oriented (g i) (h _) (m.coupon_surface i)) (Equiv.refl _) (m.coupon_bases i)

/-- On bands the endpoint change of rectangular parameters sends the directed
starting base to its match, allowing the matching's permutation of the two bases. -/
theorem exists_band_reparametrization (m : ColoredMatching I G H) (i : Fin G.surface.bands) :
    ∃ (e : Base ≃ Base) (φ : unitSquare ≃ₜ unitSquare),
      e (G.surface.band i).start = (H.surface.band (m.bands i)).start ∧
      (∀ x, (H.surface.band (m.bands i)).param (φ x).val = I.endpoint ((G.surface.band i).param x.val)) ∧
      Rectangle.LocallySmoothParameters φ ∧ Rectangle.LocallySmoothParameters φ.symm ∧
      ∀ (b : Base) (x : unitSquare), (φ x).val.2 = (e b).coordinate ↔ x.val.2 = b.coordinate := by
  obtain ⟨_,_,g,_,_,_⟩ := G.surface.orientation
  obtain ⟨_,_,h,_,_,_⟩ := H.surface.orientation
  obtain ⟨e, start, base⟩ := m.band_bases i
  obtain ⟨φ, hp, smooth, inv, ends⟩ := matched_rectangle I _ _
    (fun p hp ↦ G.surface.in_slab p (.inl (.inl (mem_iUnion.mpr ⟨i,hp⟩))))
    (image_oriented (g i) (h _) (m.band_surface i)) e base
  exact ⟨e,φ,start,hp,smooth,inv,ends⟩

end ColoredMatching

end

end Turaev94.RibbonGraphs
