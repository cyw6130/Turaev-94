/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Turaev94.RibbonGraphs.DiagramRelations

import Turaev94.Providers.RibbonWordEvaluation

/-!
# Independence of word evaluation under the relations of I.3.5
-/

@[expose] public section

namespace Turaev94

open CategoryTheory MonoidalCategory TauCeti

theorem evalWord_eq_of_wordEquiv {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [RibbonCategory C]
    {s t : List (SignedColor C)} {f g : RibbonWord s t} (h : WordEquiv true f g) :
    evalWord f = evalWord g :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Turaev94.Providers.RibbonWordEvaluation.result h
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Turaev94
-- FROZEN_ANCHOR_SUFFIX_END
