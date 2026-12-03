/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.LateralMatching
public import Turaev94.RibbonGraphs.RealizationProofs.LateralTransport
public import Turaev94.RibbonGraphs.JuxtaposedSurface

/-!
# Uniqueness of the geometric tensor representative

Any two separated juxtapositions of the same inputs determine the same colored ambient
isotopy class. Thus the existential over representatives in the tensor characterization
of the presentation reduces to equality with the class of the concrete juxtaposition.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t u v : List (SignedColor C)}
  {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
  {J K : ColoredRibbonSurface C (s ++ u) (t ++ v)}

/-- The geometric side of the frozen graph tensor characterization. -/
theorem exists_juxtaposition_iff (G : ColoredRibbonSurface C s t) (H : ColoredRibbonSurface C u v)
    (g : RibbonGraphHom C (s ++ u) (t ++ v)) :
    (∃ K, IsJuxtaposition G H K ∧ K.isotopyClass = g) ↔ (G.juxtapose H).isotopyClass = g := by
  constructor
  · rintro ⟨K,h,rfl⟩
    exact (G.isJuxtaposition_juxtapose H).isotopyClass_eq h
  · exact fun h ↦ ⟨_, G.isJuxtaposition_juxtapose H, h⟩

/-- The geometric side of the frozen tangle tensor characterization. -/
theorem exists_tangle_juxtaposition_iff (G : ColoredRibbonTangle C s t) (H : ColoredRibbonTangle C u v)
    (g : RibbonTangleHom C (s ++ u) (t ++ v)) :
    (∃ K : ColoredRibbonTangle C (s ++ u) (t ++ v), IsJuxtaposition G.val H.val K.val ∧
      Quotient.mk _ K = g) ↔ Quotient.mk _ (G.juxtapose H) = g := by
  have hj := G.val.isJuxtaposition_juxtapose H.val
  constructor
  · rintro ⟨K,h,rfl⟩
    exact RibbonTangleHom.toRibbonGraphHom_injective (hj.isotopyClass_eq h)
  · exact fun h ↦ ⟨_,hj,h⟩

end Turaev94.RibbonGraphs
