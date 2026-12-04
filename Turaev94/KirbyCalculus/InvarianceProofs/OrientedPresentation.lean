/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionComparison
public import Turaev94.KirbyCalculus.InvarianceProofs.Relabeling

/-!
# The Kirby sum under oriented reparametrization

The comparison of arbitrary projections applies pointwise after transporting
one family along the permutation and degree-one changes of parameters.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.ColoredSurgeryProjection

open CategoryTheory MonoidalCategory RibbonGraphs StandardProjection TauCeti

variable {K C I : Type*} [CommRing K] [Category* C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [RibbonCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] [Fintype I] {m n : ℕ}
  {P : SurgeryPair C m} {Q : SurgeryPair C n}

/-- The scalar sum is independent of every choice of colored projection in the family. -/
theorem kirbySum_eq (F : TuraevColors K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization → WordEquiv true d.readWord e.readWord)
    (p q : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c)) :
    kirbySum F p = kirbySum F q := by
  classical
  exact Finset.sum_congr rfl fun c _ ↦ congrArg (_ * ·) ((p c).value_eq (q c) F complete)

/-- Positive changes of angular parameter and arbitrary component permutations
preserve the Kirby sum for independently chosen families on both sides. -/
theorem kirbySum_eq_of_orientedReparametrization (F : TuraevColors K C I)
    (complete : ∀ {G H : ColoredRibbonSurface C [] []} {D : StandardProjection G}
      {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection),
      d.realization = e.realization → WordEquiv true d.readWord e.readWord)
    (labels : Fin m ≃ Fin n) (r : Fin m → AngularReparametrization)
    (graph : P.graph = Q.graph)
    (curves : ∀ i t, Q.link.curve (labels i) ((r i).angle t) = P.link.curve i t)
    (framings : ∀ i, Q.link.framing (labels i) = P.link.framing i)
    (p : (c : Fin m → I) → ColoredSurgeryProjection P (F.obj ∘ c))
    (q : (c : Fin n → I) → ColoredSurgeryProjection Q (F.obj ∘ c)) :
    kirbySum F p = kirbySum F q :=
  (kirbySum_eq F complete p (reindexFamily labels r graph curves framings F q)).trans
    (kirbySum_reindexFamily labels r graph curves framings F q)

end Turaev94.KirbyCalculus.ColoredSurgeryProjection
