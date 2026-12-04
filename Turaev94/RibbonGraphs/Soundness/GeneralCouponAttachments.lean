/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.GeneralCouponBundle

/-!
# Gluing a rigidly turning bundle to either end of a graph

Every joined component has exactly one band from the original graph, and
one further piece for every attached boundary slot on that band. This
indexes the bands of both stacks independently of the winding number.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.CouponBelt

open Set CategoryTheory

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} (n : ℤ) (G : ColoredRibbonSurface C s t)

namespace InputBundle

def component : JoinedBand (bundle n s).val.surface G.surface ≃ Fin G.surface.bands where
  toFun := Quotient.lift (Sum.elim (fun i ↦ (G.surface.ends.symm (.input i)).1) id) (fun _ _ h ↦ by
    induction h with
    | rel _ _ h => obtain ⟨i,rfl,rfl⟩ := h; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k)
  invFun b := joinedComponent _ _ (.inr b)
  left_inv A := by
    induction A using Quotient.inductionOn with
    | _ b =>
      cases b with
      | inr b => rfl
      | inl i => exact (joinedComponent_eq_at_seam (bundle n s).val.surface G.surface i).symm
  right_inv _ := rfl

theorem not_closed (A : JoinedBand (bundle n s).val.surface G.surface) : ¬ A.IsClosed _ _ := by
  obtain ⟨b,rfl⟩ := (component n G).symm.surjective A
  intro h
  obtain ⟨i,hbase⟩ := h (.inr b) rfl .bottom
  have slot : (G.surface.ends.symm (.input i)).1 = b :=
    congrArg Prod.fst ((G.surface.ends.symm_apply_eq).mpr hbase.symm)
  have member : joinedComponent (bundle n s).val.surface G.surface (.inl i) = (component n G).symm b :=
    (component n G).injective (by rw [Equiv.apply_symm_apply]; exact slot)
  obtain ⟨_,eq⟩ := h (.inl i) member .bottom
  cases eq

def openComponent : Fin G.surface.bands ≃ {A : JoinedBand (bundle n s).val.surface G.surface // ¬ A.IsClosed _ _} :=
  (component n G).symm.trans (Equiv.subtypeUnivEquiv (not_closed n G)).symm

variable {K : ColoredRibbonSurface C s t} (S : StackedRepresentative (bundle n s).val G K)

/-- The band of the new graph containing the specified old band. -/
def bands : Fin G.surface.bands ≃ Fin K.surface.bands := (openComponent n G).trans S.bands

theorem band_color (b : Fin G.surface.bands) : K.bandColor (bands n G S b) = G.bandColor b :=
  (S.band_color (openComponent n G b) (.inr b) rfl).symm

theorem band_orientation (b : Fin G.surface.bands) :
    (K.surface.band (bands n G S b)).orientedSupport =
      compressTangent (1/2) '' (G.surface.band b).orientedSupport ∪
      ⋃ (i : Fin s.length) (_ : (G.surface.ends.symm (.input i)).1 = b),
        compressTangent 0 '' ((bundle n s).val.surface.band i).orientedSupport := by
  rw [show (K.surface.band (bands n G S b)).orientedSupport = _ from S.band_orientation (openComponent n G b)]
  ext x
  constructor
  · intro h
    obtain ⟨⟨i,he⟩,hx⟩ := mem_iUnion.mp h
    have e := congrArg (component n G) he
    cases i with
    | inr j =>
      change j = b at e
      subst j
      exact Or.inl hx
    | inl i =>
      change (G.surface.ends.symm (.input i)).1 = b at e
      exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨e,hx⟩⟩)
  · rintro (hx|hx)
    · exact mem_iUnion.mpr ⟨⟨.inr b,rfl⟩,hx⟩
    · obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨.inl i,(component n G).injective hi⟩,hx⟩

end InputBundle

namespace OutputBundle

def component : JoinedBand G.surface (bundle n t).val.surface ≃ Fin G.surface.bands where
  toFun := Quotient.lift (Sum.elim id (fun i ↦ (G.surface.ends.symm (.output i)).1)) (fun _ _ h ↦ by
    induction h with
    | rel _ _ h => obtain ⟨i,rfl,rfl⟩ := h; rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k)
  invFun b := joinedComponent _ _ (.inl b)
  left_inv A := by
    induction A using Quotient.inductionOn with
    | _ b =>
      cases b with
      | inl b => rfl
      | inr i => exact (joinedComponent_eq_at_seam G.surface (bundle n t).val.surface i)
  right_inv _ := rfl

theorem not_closed (A : JoinedBand G.surface (bundle n t).val.surface) : ¬ A.IsClosed _ _ := by
  obtain ⟨b,rfl⟩ := (component n G).symm.surjective A
  intro h
  obtain ⟨i,hbase⟩ := h (.inl b) rfl .bottom
  have slot : (G.surface.ends.symm (.output i)).1 = b :=
    congrArg Prod.fst ((G.surface.ends.symm_apply_eq).mpr hbase.symm)
  have member : joinedComponent G.surface (bundle n t).val.surface (.inr i) = (component n G).symm b :=
    (component n G).injective (by rw [Equiv.apply_symm_apply]; exact slot)
  obtain ⟨_,eq⟩ := h (.inr i) member .top
  cases eq

def openComponent : Fin G.surface.bands ≃ {A : JoinedBand G.surface (bundle n t).val.surface // ¬ A.IsClosed _ _} :=
  (component n G).symm.trans (Equiv.subtypeUnivEquiv (not_closed n G)).symm

variable {K : ColoredRibbonSurface C s t} (S : StackedRepresentative G (bundle n t).val K)

/-- The band of the new graph containing the specified old band. -/
def bands : Fin G.surface.bands ≃ Fin K.surface.bands := (openComponent n G).trans S.bands

theorem band_color (b : Fin G.surface.bands) : K.bandColor (bands n G S b) = G.bandColor b :=
  (S.band_color (openComponent n G b) (.inl b) rfl).symm

theorem band_orientation (b : Fin G.surface.bands) :
    (K.surface.band (bands n G S b)).orientedSupport =
      compressTangent 0 '' (G.surface.band b).orientedSupport ∪
      ⋃ (i : Fin t.length) (_ : (G.surface.ends.symm (.output i)).1 = b),
        compressTangent (1/2) '' ((bundle n t).val.surface.band i).orientedSupport := by
  rw [show (K.surface.band (bands n G S b)).orientedSupport = _ from S.band_orientation (openComponent n G b)]
  ext x
  constructor
  · intro h
    obtain ⟨⟨i,he⟩,hx⟩ := mem_iUnion.mp h
    have e := congrArg (component n G) he
    cases i with
    | inl j =>
      change j = b at e
      subst j
      exact Or.inl hx
    | inr i =>
      change (G.surface.ends.symm (.output i)).1 = b at e
      exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨e,hx⟩⟩)
  · rintro (hx|hx)
    · exact mem_iUnion.mpr ⟨⟨.inl b,rfl⟩,hx⟩
    · obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨.inr i,(component n G).injective hi⟩,hx⟩

/-- Compression leaves each input port on its original band, even when other
pieces have been attached to one or both of that band's ends. -/
theorem input_band (i : Fin s.length) :
    (K.surface.ends.symm (.input i)).1 = bands n G S (G.surface.ends.symm (.input i)).1 := by
  let b := (G.surface.ends.symm (.input i)).1
  let p : Space := ((i.val:ℝ)+1,0,0)
  have mem : p ∈ standardInterval i 0 := by
    refine ⟨⟨?_,?_⟩,rfl,rfl⟩ <;> dsimp [p] <;> linarith
  have base {k l : ℕ} (J : RibbonSurface k l) (j : Fin k) :
      (J.band (J.ends.symm (.input j)).1).base (J.ends.symm (.input j)).2 = standardInterval j 0 := by
    rw [J.base_eq,Prod.mk.eta,Equiv.apply_symm_apply]
  have lower : p ∈ (G.surface.band b).support := (G.surface.band b).base_subset_support _
    ((base G.surface i).symm ▸ mem)
  have incl : compressHeight 0 '' (G.surface.band b).support ⊆ (K.surface.band (bands n G S b)).support := by
    rw [K.surface.band_support_eq_image,band_orientation,image_union,G.surface.fst_image_compressTangent_band]
    exact subset_union_left
  have self : compressHeight 0 p = p := Prod.ext rfl (Prod.ext rfl (by dsimp [p,compressHeight]; norm_num))
  exact (boundary_band_eq K.surface _ (self ▸ incl (mem_image_of_mem _ lower)) _ _
    ((base K.surface i).symm ▸ mem)).symm

end OutputBundle

end

end Turaev94.RibbonGraphs.CouponBelt
