/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.CableDrawings
public import Turaev94.KirbyCalculus.MovesProofs.HandleSlideLinking
public import Turaev94.KirbyCalculus.InvarianceProofs.Descent

/-!
# Closing the handle-slide resolution and summing the spectator colors

Fix the colors away from the stationary component. Its remaining sum is
the dimension-weighted cable identity. Reindexing along the component
labels and applying signature preservation gives the normalized equality.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory MonoidalCategory TauCeti ColoredSurgeryProjection

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] [DecidableEq I]
  {m : ℕ} {P Q : SurgeryPair C m}

omit [DecidableEq I] in
/-- Split off the sum over the color at any chosen component. All other
components, including the moving one, retain their colors in the inner sum. -/
private theorem sum_colorings_at (F : TuraevColors K C I) (s : Fin m) (u : (Fin m → I) → K) :
    ∑ c : Fin m → I, (∏ i, F.colorDim (c i)) * u c =
      ∑ b : {i : Fin m // i ≠ s} → I, (∏ i, F.colorDim (b i)) *
        ∑ j : I, F.colorDim j * u ((Equiv.funSplitAt s I).symm (j,b)) := by
  classical
  let e := Equiv.funSplitAt s I
  rw [← e.symm.sum_comp (fun c ↦ (∏ i, F.colorDim (c i)) * u c),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let c := e.symm (j,b)
  have spec : e c = (j,b) := e.apply_symm_apply _
  have away (i : {i : Fin m // i ≠ s}) : c i = b i := congrFun (congrArg Prod.snd spec) i
  have cs : c s = j := congrArg Prod.fst spec
  change (∏ i, F.colorDim (c i)) * u c = (∏ i, F.colorDim (b i)) * (F.colorDim j * u c)
  rw [Fintype.prod_eq_mul_prod_compl s,cs]
  have remain : ∏ x ∈ ({s}ᶜ : Finset (Fin m)), F.colorDim (c x) = ∏ x : {i // i ≠ s}, F.colorDim (b x) := by
    calc
      _ = ∏ x : {i // i ≠ s}, F.colorDim (c x) :=
        Finset.prod_subtype _ (by simp) _
      _ = _ := Finset.prod_congr rfl fun x _ ↦ congrArg F.colorDim (away x)
  rw [remain]
  ring

/-- A fixed-color resolution in the same scalar exterior on the two sides
of the band move suffices for arbitrary labeling of the surgery components. -/
theorem HandleSlide.normalizedKirbySum_eq_of_cableResolution (h : HandleSlide P Q)
    (F : ModularCategory K C I) (D Δ : Kˣ)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin m → I) → ColoredSurgeryProjection Q (F.obj ∘ c))
    (resolve : ∀ b : {i : Fin m // i ≠ h.stationary} → I,
      let color (j : I) := (Equiv.funSplitAt h.stationary I).symm (j,b)
      ∃ (X : C) (n : I → I → ℕ)
        (g : ∀ j k, Fin (n j k) → (F.obj j ⊗ X ⟶ F.obj k))
        (f : ∀ j k, Fin (n j k) → (F.obj k ⟶ F.obj j ⊗ X))
        (close : ∀ k, (F.obj k ⊗ Xᘁ ⟶ F.obj k ⊗ Xᘁ) →ₗ[K] K),
        (∀ j, ∑ k, ∑ a, g j k a ≫ f j k a = 𝟙 (F.obj j ⊗ X)) ∧
        (∀ j, (p (color j)).value F.toTuraevColors = ∑ k, ∑ a, close k
          (cableCapEquiv K (F.obj j) X (F.obj k) (f j k a) ≫
            cableCupEquiv K (F.obj j) X (F.obj k) (g j k a))) ∧
        ∀ k, (q (color k ∘ h.components.symm)).value F.toTuraevColors = close k (𝟙 _)) :
    normalizedKirbySum F.toTuraevColors D Δ p = normalizedKirbySum F.toTuraevColors D Δ q := by
  classical
  unfold normalizedKirbySum
  rw [h.signature_eq]
  congr 1
  unfold kirbySum
  let e := h.components.arrowCongr (Equiv.refl I)
  rw [← e.sum_comp (fun c ↦ (∏ i, F.colorDim (c i)) * (q c).value F.toTuraevColors)]
  have weight (c : Fin m → I) : ∏ i, F.colorDim (e c i) = ∏ i, F.colorDim (c i) := by
    rw [← h.components.prod_comp (fun i ↦ F.colorDim (e c i))]
    simp [e,Equiv.arrowCongr]
  simp only [weight]
  rw [sum_colorings_at F.toTuraevColors h.stationary (fun c ↦ (p c).value F.toTuraevColors),
    sum_colorings_at F.toTuraevColors h.stationary (fun c ↦ (q (e c)).value F.toTuraevColors)]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  obtain ⟨X,n,g,f,close,res,old,new⟩ := resolve b
  change (∑ j, F.colorDim j * _) = ∑ k, F.colorDim k *
    (q ((Equiv.funSplitAt h.stationary I).symm (k,b) ∘ h.components.symm)).value _
  simp only [old,new]
  exact F.sum_colorDim_cableResolution_in_context X n g f res close

end Turaev94.KirbyCalculus
