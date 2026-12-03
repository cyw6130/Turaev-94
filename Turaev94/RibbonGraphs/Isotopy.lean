/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Coloring
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Smooth ambient isotopy of colored ribbon surfaces

An ambient isotopy is a jointly smooth family of diffeomorphisms of the slab, fixed on its
boundary planes (Turaev I.2.1–2.3 and ruling A1). Its two directions have smooth extensions
in the time and spatial coordinates. Pieces are compared by their oriented embedded images.
A band has a directed starting base. On an oriented annulus, selecting the boundary circle
whose induced direction agrees with the directed core records its direction intrinsically.
This permits different parametrizations of the same directed pieces.

At each coupon, incidence is preserved by its ordered lists of geometric attachment intervals.
The chart coordinates of an interval can vary during an isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

/-- The closed slab used for the ambient isotopies. -/
def slab : Set Space := {p | p.2.2 ∈ Icc 0 1}

/-- A smooth ambient isotopy relative to the two boundary planes. -/
structure AmbientIsotopy where
  forward : ℝ × Space → Space
  backward : ℝ × Space → Space
  smooth : ContDiff ℝ (⊤ : ℕ∞) forward
  smooth_inv : ContDiff ℝ (⊤ : ℕ∞) backward
  maps_slab : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun x ↦ forward (t, x)) slab slab
  inv_maps_slab : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun x ↦ backward (t, x)) slab slab
  left_inv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, backward (t, forward (t, x)) = x
  right_inv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ slab, forward (t, backward (t, x)) = x
  start : ∀ x ∈ slab, forward (0, x) = x
  fixed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Space, x.2.2 = 0 ∨ x.2.2 = 1 → forward (t, x) = x

/-- The terminal diffeomorphism, on the chosen smooth extension to ambient coordinates. -/
def AmbientIsotopy.endpoint (I : AmbientIsotopy) (x : Space) := I.forward (1, x)

namespace AmbientIsotopy

/-- The stationary isotopy. -/
def refl : AmbientIsotopy where
  forward := Prod.snd
  backward := Prod.snd
  smooth := contDiff_snd
  smooth_inv := contDiff_snd
  maps_slab _ _ := mapsTo_id _
  inv_maps_slab _ _ := mapsTo_id _
  left_inv _ _ _ _ := rfl
  right_inv _ _ _ _ := rfl
  start _ _ := rfl
  fixed _ _ _ _ := rfl

/-- Inverse at every time. -/
def symm (I : AmbientIsotopy) : AmbientIsotopy where
  forward := I.backward
  backward := I.forward
  smooth := I.smooth_inv
  smooth_inv := I.smooth
  maps_slab := I.inv_maps_slab
  inv_maps_slab := I.maps_slab
  left_inv := I.right_inv
  right_inv := I.left_inv
  start x hx := by
    have h := I.left_inv 0 ⟨le_rfl, zero_le_one⟩ x hx
    rwa [I.start x hx] at h
  fixed t ht x hx := by
    have hs : x ∈ slab := by
      rcases hx with hx | hx
      · exact ⟨hx.ge, hx.trans_le zero_le_one⟩
      · exact ⟨zero_le_one.trans_eq hx.symm, hx.le⟩
    have h := I.left_inv t ht x hs
    rwa [I.fixed t ht x hx] at h

/-- Compose the two diffeomorphisms at the same time parameter. -/
def trans (I J : AmbientIsotopy) : AmbientIsotopy where
  forward p := J.forward (p.1, I.forward p)
  backward p := I.backward (p.1, J.backward p)
  smooth := J.smooth.comp (contDiff_fst.prodMk I.smooth)
  smooth_inv := I.smooth_inv.comp (contDiff_fst.prodMk J.smooth_inv)
  maps_slab t ht := (J.maps_slab t ht).comp (I.maps_slab t ht)
  inv_maps_slab t ht := (I.inv_maps_slab t ht).comp (J.inv_maps_slab t ht)
  left_inv t ht x hx := by rw [J.left_inv t ht _ (I.maps_slab t ht hx), I.left_inv t ht x hx]
  right_inv t ht x hx := by rw [I.right_inv t ht _ (J.inv_maps_slab t ht hx), J.right_inv t ht x hx]
  start x hx := by rw [I.start x hx, J.start x hx]
  fixed t ht x hx := by rw [I.fixed t ht x hx, J.fixed t ht x hx]

theorem differentiable_endpoint (I : AmbientIsotopy) : Differentiable ℝ I.endpoint :=
  (I.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)

end AmbientIsotopy

/-- The embedded patch and its positive transverse half-spaces in ambient tangent coordinates. -/
def SmoothPatch.orientedSupport (P : SmoothPatch) : Set (Space × Space) :=
  {x | ∃ p ∈ unitSquare, P.param p = x.1 ∧
    0 < orientedVolume (fderiv ℝ P.param p (1, 0)) (fderiv ℝ P.param p (0, 1)) x.2}

/-- Differential transport of an ambient point and transverse vector. -/
noncomputable def AmbientIsotopy.tangentEndpoint (I : AmbientIsotopy) (x : Space × Space) :
    Space × Space :=
  (I.endpoint x.1, fderiv ℝ I.endpoint x.1 x.2)

namespace AmbientIsotopy

theorem tangentEndpoint_trans (I J : AmbientIsotopy) :
    (I.trans J).tangentEndpoint = J.tangentEndpoint ∘ I.tangentEndpoint := by
  funext x
  change (_, fderiv ℝ (J.endpoint ∘ I.endpoint) x.1 x.2) = _
  rw [fderiv_comp x.1 (J.differentiable_endpoint _) (I.differentiable_endpoint x.1)]
  rfl

theorem tangentEndpoint_refl : refl.tangentEndpoint = id := by
  funext x
  change (x.1, fderiv ℝ id x.1 x.2) = x
  rw [fderiv_id]
  rfl

theorem leftInvOn_endpoint (I : AmbientIsotopy) : LeftInvOn I.symm.endpoint I.endpoint slab :=
  fun x hx ↦ I.left_inv 1 ⟨zero_le_one, le_rfl⟩ x hx

theorem leftInvOn_tangentEndpoint (I : AmbientIsotopy) :
    LeftInvOn I.symm.tangentEndpoint I.tangentEndpoint {x | x.1 ∈ slab} := by
  intro ⟨p,v⟩ hp
  have hs : UniqueDiffOn ℝ slab := by
    have h : slab = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Icc 0 1) := by
      ext x
      simp only [slab, mem_prod, mem_univ, true_and, mem_ofPred_eq]
    rw [h]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
  have hcomp := I.symm.differentiable_endpoint.comp I.differentiable_endpoint
  have heq : EqOn (I.symm.endpoint ∘ I.endpoint) id slab := I.leftInvOn_endpoint
  have hd := fderivWithin_congr' (𝕜 := ℝ) heq hp
  rw [fderivWithin_eq_fderiv (hs _ hp) (hcomp p),
    fderivWithin_eq_fderiv (hs _ hp) (differentiableAt_id), fderiv_id,
    fderiv_comp p (I.symm.differentiable_endpoint _) (I.differentiable_endpoint p)] at hd
  exact Prod.ext (I.leftInvOn_endpoint hp) (DFunLike.congr_fun hd v)

end AmbientIsotopy

/-- The boundary circle representing the core direction via the annular surface orientation.
In the positive angular parametrization the induced direction on the lower circle is increasing. -/
def Annulus.directedBoundary (B : Annulus) : Set Space :=
  B.base (if B.increasing then .bottom else .top)

/-- The embedded intervals occupied by band ends in their order along the coupon base. -/
def RibbonSurface.attachmentImages (G : RibbonSurface k l) (q : Fin G.coupons)
    (e : Base) : List (Set Space) :=
  List.ofFn fun i : Fin (G.arity q e) ↦
    (fun x ↦ (G.coupon q).param (x, e.coordinate)) ''
      Icc (G.interval q e i).left (G.interval q e i).right

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)}

/-- Endpoint matching for a colored ambient isotopy, allowing independent renumbering
of the three kinds of pieces. Objects and coupon morphisms are exactly the transported colors. -/
structure ColoredMatching (I : AmbientIsotopy) (G H : ColoredRibbonSurface C s t) where
  bands : Fin G.surface.bands ≃ Fin H.surface.bands
  annuli : Fin G.surface.annuli ≃ Fin H.surface.annuli
  coupons : Fin G.surface.coupons ≃ Fin H.surface.coupons
  band_surface : ∀ b, I.tangentEndpoint '' (G.surface.band b).orientedSupport =
    (H.surface.band (bands b)).orientedSupport
  band_bases : ∀ b, ∃ e : Base ≃ Base, e (G.surface.band b).start = (H.surface.band (bands b)).start ∧
    ∀ d, I.endpoint '' (G.surface.band b).base d = (H.surface.band (bands b)).base (e d)
  band_color : ∀ b, G.bandColor b = H.bandColor (bands b)
  annulus_surface : ∀ a, I.tangentEndpoint '' (G.surface.annulus a).orientedSupport =
    (H.surface.annulus (annuli a)).orientedSupport
  annulus_direction : ∀ a, I.endpoint '' (G.surface.annulus a).directedBoundary =
    (H.surface.annulus (annuli a)).directedBoundary
  annulus_color : ∀ a, G.annulusColor a = H.annulusColor (annuli a)
  coupon_surface : ∀ q, I.tangentEndpoint '' (G.surface.coupon q).orientedSupport =
    (H.surface.coupon (coupons q)).orientedSupport
  coupon_bases : ∀ q e, I.endpoint '' (G.surface.coupon q).base e =
    (H.surface.coupon (coupons q)).base e
  coupon_attachments : ∀ q e, (G.surface.attachmentImages q e).map (I.endpoint '' ·) =
    H.surface.attachmentImages (coupons q) e
  coupon_boundary : ∀ q e, G.surface.couponBoundary G.bandColor q e =
    H.surface.couponBoundary H.bandColor (coupons q) e
  coupon_color : ∀ q, HEq (G.couponColor q) (H.couponColor (coupons q))

private theorem oriented_subset {P : SmoothPatch} (h : P.support ⊆ slab) :
    P.orientedSupport ⊆ {x | x.1 ∈ slab} := by
  rintro x ⟨p, hp, e, _⟩
  exact h ⟨p, hp, e⟩

private theorem band_subset (G : RibbonSurface k l) (b : Fin G.bands) :
    (G.band b).support ⊆ slab := fun p hp ↦
  G.in_slab p (Or.inl (Or.inl (mem_iUnion.mpr ⟨b,hp⟩)))

private theorem annulus_subset (G : RibbonSurface k l) (a : Fin G.annuli) :
    (G.annulus a).support ⊆ slab := fun p hp ↦
  G.in_slab p (Or.inl (Or.inr (mem_iUnion.mpr ⟨a,hp⟩)))

private theorem coupon_subset (G : RibbonSurface k l) (q : Fin G.coupons) :
    (G.coupon q).support ⊆ slab := fun p hp ↦ G.in_slab p (Or.inr (mem_iUnion.mpr ⟨q,hp⟩))

private theorem attachment_subset (G : RibbonSurface k l) (q : Fin G.coupons) (e : Base)
    (S : Set Space) (hs : S ∈ G.attachmentImages q e) : S ⊆ slab := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  rintro _ ⟨x, hx, rfl⟩
  apply coupon_subset G q
  apply (G.coupon q).base_subset_support e
  exact ⟨x, ⟨(G.interval q e i).left_pos.le.trans hx.1, hx.2.trans (G.interval q e i).right_lt_one.le⟩, rfl⟩

private theorem LeftInvOn.reverseImage {α : Type*} {f g : α → α} {U P Q : Set α}
    (hinv : LeftInvOn g f U) (hP : P ⊆ U) (h : f '' P = Q) : g '' Q = P := by
  rw [← h, hinv.image_image' hP]

namespace ColoredMatching

variable {G H L : ColoredRibbonSurface C s t} {I J : AmbientIsotopy}

/-- The stationary isotopy preserves every marked piece. -/
def refl (G : ColoredRibbonSurface C s t) : ColoredMatching AmbientIsotopy.refl G G where
  bands := Equiv.refl _
  annuli := Equiv.refl _
  coupons := Equiv.refl _
  band_surface _ := by rw [AmbientIsotopy.tangentEndpoint_refl, Set.image_id]; rfl
  band_bases _ := ⟨Equiv.refl _, rfl, fun _ ↦ Set.image_id' _⟩
  band_color _ := rfl
  annulus_surface _ := by rw [AmbientIsotopy.tangentEndpoint_refl, Set.image_id]; rfl
  annulus_direction _ := Set.image_id' _
  annulus_color _ := rfl
  coupon_surface _ := by rw [AmbientIsotopy.tangentEndpoint_refl, Set.image_id]; rfl
  coupon_bases _ _ := Set.image_id' _
  coupon_attachments _ _ := by
    change List.map (fun S ↦ id '' S) _ = _
    simp only [Set.image_id, List.map_id', Equiv.refl_apply]
  coupon_boundary _ _ := rfl
  coupon_color _ := HEq.rfl

/-- Composition preserves the matching, including the ordering of coupon attachments. -/
def trans (h : ColoredMatching I G H) (j : ColoredMatching J H L) :
    ColoredMatching (I.trans J) G L where
  bands := h.bands.trans j.bands
  annuli := h.annuli.trans j.annuli
  coupons := h.coupons.trans j.coupons
  band_surface b := by
    rw [AmbientIsotopy.tangentEndpoint_trans, Set.image_comp, h.band_surface, j.band_surface]
    rfl
  band_bases b := by
    obtain ⟨e, he, hb⟩ := h.band_bases b
    obtain ⟨d, hd, hc⟩ := j.band_bases (h.bands b)
    refine ⟨e.trans d, ?_, fun u ↦ ?_⟩
    · exact (congrArg d he).trans hd
    · change (J.endpoint ∘ I.endpoint) '' _ = _
      rw [Set.image_comp J.endpoint I.endpoint, hb, hc]
      rfl
  band_color b := (h.band_color b).trans (j.band_color _)
  annulus_surface a := by
    rw [AmbientIsotopy.tangentEndpoint_trans, Set.image_comp, h.annulus_surface, j.annulus_surface]
    rfl
  annulus_direction a := by
    change (J.endpoint ∘ I.endpoint) '' _ = _
    rw [Set.image_comp J.endpoint I.endpoint, h.annulus_direction, j.annulus_direction]
    rfl
  annulus_color a := (h.annulus_color a).trans (j.annulus_color _)
  coupon_surface q := by
    rw [AmbientIsotopy.tangentEndpoint_trans, Set.image_comp, h.coupon_surface, j.coupon_surface]
    rfl
  coupon_bases q e := by
    change (J.endpoint ∘ I.endpoint) '' _ = _
    rw [Set.image_comp J.endpoint I.endpoint, h.coupon_bases, j.coupon_bases]
    rfl
  coupon_attachments q e := by
    rw [Equiv.trans_apply, ← j.coupon_attachments (h.coupons q) e, ← h.coupon_attachments, List.map_map]
    apply List.map_congr_left
    intro S _
    exact (Set.image_image J.endpoint I.endpoint S).symm
  coupon_boundary q e := (h.coupon_boundary q e).trans (j.coupon_boundary _ e)
  coupon_color q := (h.coupon_color q).trans (j.coupon_color _)

/-- Inverting the terminal diffeomorphism transports the entire marked surface back. -/
def symm (h : ColoredMatching I G H) : ColoredMatching I.symm H G where
  bands := h.bands.symm
  annuli := h.annuli.symm
  coupons := h.coupons.symm
  band_surface b := by
    obtain ⟨b, rfl⟩ := h.bands.surjective b
    rw [Equiv.symm_apply_apply]
    exact LeftInvOn.reverseImage I.leftInvOn_tangentEndpoint
      (oriented_subset (band_subset _ b)) (h.band_surface b)
  band_bases b := by
    obtain ⟨b, rfl⟩ := h.bands.surjective b
    obtain ⟨e, he, hb⟩ := h.band_bases b
    rw [Equiv.symm_apply_apply]
    refine ⟨e.symm, (e.symm_apply_eq.mpr he.symm), fun d ↦ ?_⟩
    obtain ⟨d, rfl⟩ := e.surjective d
    rw [Equiv.symm_apply_apply]
    exact LeftInvOn.reverseImage I.leftInvOn_endpoint
      (((G.surface.band b).base_subset_support d).trans (band_subset _ b)) (hb d)
  band_color b := by
    obtain ⟨b,rfl⟩ := h.bands.surjective b
    simpa only [Equiv.symm_apply_apply] using (h.band_color b).symm
  annulus_surface a := by
    obtain ⟨a,rfl⟩ := h.annuli.surjective a
    rw [Equiv.symm_apply_apply]
    exact LeftInvOn.reverseImage I.leftInvOn_tangentEndpoint
      (oriented_subset (annulus_subset _ a)) (h.annulus_surface a)
  annulus_direction a := by
    obtain ⟨a,rfl⟩ := h.annuli.surjective a
    rw [Equiv.symm_apply_apply]
    exact LeftInvOn.reverseImage I.leftInvOn_endpoint
      (((G.surface.annulus a).base_subset_support _).trans (annulus_subset _ a)) (h.annulus_direction a)
  annulus_color a := by
    obtain ⟨a,rfl⟩ := h.annuli.surjective a
    simpa only [Equiv.symm_apply_apply] using (h.annulus_color a).symm
  coupon_surface q := by
    obtain ⟨q,rfl⟩ := h.coupons.surjective q
    rw [Equiv.symm_apply_apply]
    exact LeftInvOn.reverseImage I.leftInvOn_tangentEndpoint
      (oriented_subset (coupon_subset _ q)) (h.coupon_surface q)
  coupon_bases q e := by
    obtain ⟨q,rfl⟩ := h.coupons.surjective q
    rw [Equiv.symm_apply_apply]
    exact LeftInvOn.reverseImage I.leftInvOn_endpoint
      (((G.surface.coupon q).base_subset_support e).trans (coupon_subset _ q)) (h.coupon_bases q e)
  coupon_attachments q e := by
    obtain ⟨q,rfl⟩ := h.coupons.surjective q
    rw [Equiv.symm_apply_apply, ← h.coupon_attachments, List.map_map]
    conv_rhs => rw [← List.map_id (G.surface.attachmentImages q e)]
    apply List.map_congr_left
    intro S hS
    exact I.leftInvOn_endpoint.image_image' (attachment_subset _ q e S hS)
  coupon_boundary q e := by
    obtain ⟨q,rfl⟩ := h.coupons.surjective q
    simpa only [Equiv.symm_apply_apply] using (h.coupon_boundary q e).symm
  coupon_color q := by
    obtain ⟨q,rfl⟩ := h.coupons.surjective q
    have move {i j : Fin G.surface.coupons} (hij : i = j) :
        HEq (G.couponColor i) (G.couponColor j) := by
      cases hij
      rfl
    exact (h.coupon_color q).symm.trans (move (h.coupons.symm_apply_apply q).symm)

end ColoredMatching

/-- A single smooth ambient isotopy carrying all geometric pieces and their colors. -/
def AmbientIsotopic (G H : ColoredRibbonSurface C s t) : Prop :=
  ∃ I : AmbientIsotopy, Nonempty (ColoredMatching I G H)

/-- Ambient isotopy with a color-preserving endpoint matching is an equivalence relation. -/
theorem ambientIsotopic_equivalence :
    Equivalence (AmbientIsotopic (C := C) (s := s) (t := t)) where
  refl G := ⟨AmbientIsotopy.refl, ⟨ColoredMatching.refl G⟩⟩
  symm := fun ⟨I, ⟨h⟩⟩ ↦ ⟨I.symm, ⟨h.symm⟩⟩
  trans := fun ⟨I, ⟨h⟩⟩ ⟨J, ⟨j⟩⟩ ↦ ⟨I.trans J, ⟨h.trans j⟩⟩

/-- The equivalence relation of colored ambient isotopy. -/
def coloredIsotopySetoid (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (s t : List (SignedColor C)) : Setoid (ColoredRibbonSurface C s t) :=
  ⟨AmbientIsotopic, ambientIsotopic_equivalence⟩

/-- Isotopy classes of colored embedded surfaces with fixed signed boundary words. -/
abbrev RibbonGraphHom (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (s t : List (SignedColor C)) :=
  Quotient (coloredIsotopySetoid C s t)

/-- The class of a geometric presentation. -/
def ColoredRibbonSurface.isotopyClass (G : ColoredRibbonSurface C s t) : RibbonGraphHom C s t :=
  Quotient.mk _ G

theorem AmbientIsotopic.isotopyClass_eq {G H : ColoredRibbonSurface C s t}
    (h : AmbientIsotopic G H) : G.isotopyClass = H.isotopyClass :=
  Quotient.sound h

/-- Equality of classes is witnessed by a single smooth ambient isotopy. -/
@[simp]
theorem ColoredRibbonSurface.isotopyClass_eq_iff (G H : ColoredRibbonSurface C s t) :
    G.isotopyClass = H.isotopyClass ↔ AmbientIsotopic G H :=
  ⟨Quotient.exact, fun h ↦ h.isotopyClass_eq⟩

/-- Tangle morphisms have coupon-free representatives. -/
abbrev RibbonTangleHom (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (s t : List (SignedColor C)) :=
  Quotient ((coloredIsotopySetoid C s t).comap (Subtype.val : ColoredRibbonTangle C s t → _))

/-- Forget the coupon-free condition on an isotopy class. -/
def RibbonTangleHom.toRibbonGraphHom : RibbonTangleHom C s t → RibbonGraphHom C s t :=
  Quotient.map' Subtype.val fun _ _ h ↦ h

theorem RibbonTangleHom.toRibbonGraphHom_injective :
    Function.Injective (toRibbonGraphHom (C := C) (s := s) (t := t)) := by
  intro a b
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact fun h ↦ Quotient.sound ((a.val.isotopyClass_eq_iff b.val).1 h)

end Turaev94.RibbonGraphs
