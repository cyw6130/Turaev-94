/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Generators
public import Turaev94.RibbonGraphs.Category
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendSlicing
public import Turaev94.RibbonGraphs.RealizationProofs.Tangle

/-!
# Single slices for the canonical cup and cap
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SlicedBend

open RibbonGraphs CategoryTheory StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

open _root_.Turaev94.RibbonGraphs.QuadraticBend (coreHeight depth)

private theorem cup_trace (V : C) (i : Fin (reparamColored (Bend.coloredCup V .bottom).val).surface.bands)
    (t : ℝ) : (reparamColored (Bend.coloredCup V .bottom).val).surface.projectedCore (.inl i) t =
      (3/2 + (119/100)*(1/2)*(2*t-1), coreHeight (119/100) 1 t) := by
  change picture ((reparamBand (Bend.band 1 1 one_ne_zero .bottom)).param (1/2,t)) = _
  rw [core_param]
  dsimp [picture, coreHeight, depth]
  congr 1 <;> ring

private theorem cap_trace (V : C) (i : Fin (reparamColored (Bend.coloredCap V .top).val).surface.bands)
    (t : ℝ) : (reparamColored (Bend.coloredCap V .top).val).surface.projectedCore (.inl i) t =
      (3/2 + (-119/100)*(1/2)*(2*t-1), coreHeight (-119/100) 0 t) := by
  change picture ((reparamBand (Bend.band (-1) 0 (neg_ne_zero.mpr one_ne_zero) .top)).param (1/2,t)) = _
  rw [core_param]
  dsimp [picture, coreHeight, depth]
  congr 1 <;> ring

private theorem cup_read (V : C) :
    (feature (cup_trace V) (by norm_num) (0 : Fin 1)).read = ⟨_,_,RibbonWord.cup V⟩ := by
  unfold feature
  rw [dite_eq_left (by norm_num : 0 < (119/100 : ℝ))]
  dsimp only [LocalFeature.read]
  have ht := congrArg Prod.fst (tangent_eq (cup_trace V) (0 : Fin 1) ⟨1/2, by norm_num⟩)
  have hd : (reparamColored (Bend.coloredCup V .bottom).val).surface.direction (.inl (0 : Fin 1)) = 1 := rfl
  have pos : 0 < (reparamColored (Bend.coloredCup V .bottom).val).surface.direction (.inl (0 : Fin 1)) *
      ((reparamColored (Bend.coloredCup V .bottom).val).surface.tangent (center (0 : Fin 1))).1 := by
    erw [hd, ht]
    norm_num
  erw [ite_eq_left pos]
  rfl

private theorem cap_read (V : C) :
    (feature (cap_trace V) (by norm_num) (0 : Fin 1)).read = ⟨_,_,RibbonWord.cap V⟩ := by
  unfold feature
  rw [dite_eq_right (by norm_num : ¬ 0 < (-119/100 : ℝ))]
  dsimp only [LocalFeature.read]
  have ht := congrArg Prod.fst (tangent_eq (cap_trace V) (0 : Fin 1) ⟨1/2, by norm_num⟩)
  have hd : (reparamColored (Bend.coloredCap V .top).val).surface.direction (.inl (0 : Fin 1)) = -1 := rfl
  have pos : 0 < (reparamColored (Bend.coloredCap V .top).val).surface.direction (.inl (0 : Fin 1)) *
      ((reparamColored (Bend.coloredCap V .top).val).surface.tangent (center (0 : Fin 1))).1 := by
    erw [hd, ht]
    norm_num
  erw [ite_eq_left pos]
  rfl

private theorem realizes_of_single_event {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}
    {D : StandardProjection G} (hg : D.IsGeneric) (F : LocalFeature G)
    (hctx : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = (F.event.lower D + F.event.upper D)/2 →
      (G.surface.location p).1 ∈ Set.Icc (F.event.left D) (F.event.right D))
    (onlyEvent : ∀ e : Event G, e.Occurs → e = F.event) (w : RibbonWord s t) (he : F.read = ⟨s,t,w⟩) :
    w.Realizes G.isotopyClass :=
  ⟨G,D,.ofSingleRead hg F hctx onlyEvent w he,rfl,SlicedProjection.ofSingleRead_readWord true ..⟩

theorem realizes_cup (V : C) :
    (RibbonWord.cup V).Realizes (Bend.coloredCup V .bottom).val.isotopyClass := by
  rw [← reparam_isotopyClass (Bend.coloredCup V .bottom).val]
  have hf : (119/100 : ℝ) ≠ 0 := by norm_num
  apply realizes_of_single_event
    (projection_isGeneric (cup_trace V) hf (0 : Fin 1) rfl rfl rfl (fun _ => reparam_blackboard 1 1 one_ne_zero .bottom))
    _ (feature_context (cup_trace V) hf (0 : Fin 1) rfl) (event_eq_extremum (cup_trace V) hf (0 : Fin 1) rfl rfl rfl)
    _ (cup_read V)

theorem realizes_cap (V : C) :
    (RibbonWord.cap V).Realizes (Bend.coloredCap V .top).val.isotopyClass := by
  rw [← reparam_isotopyClass (Bend.coloredCap V .top).val]
  have hf : (-119/100 : ℝ) ≠ 0 := by norm_num
  apply realizes_of_single_event
    (projection_isGeneric (cap_trace V) hf (0 : Fin 1) rfl rfl rfl
      (fun _ => reparam_blackboard (-1) 0 (neg_ne_zero.mpr one_ne_zero) .top))
    _ (feature_context (cap_trace V) hf (0 : Fin 1) rfl) (event_eq_extremum (cap_trace V) hf (0 : Fin 1) rfl rfl rfl)
    _ (cap_read V)

end Turaev94.RibbonGraphs.SlicedBend
