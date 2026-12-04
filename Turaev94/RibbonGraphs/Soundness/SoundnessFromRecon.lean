/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BundleTwist
public import Turaev94.RibbonGraphs.Soundness.CouponSlideModelSlicing

/-!
# Soundness of Turaev's ribbon word presentation from slice reconstruction

The two sliced endpoints of the coupon slide and the rigid bundle turn
realize the coupon relations for arbitrary signed boundaries. Together with
the reconstructed tangle moves they give soundness on complete projections.
-/

@[expose] public section

namespace Turaev94.RibbonWord

open CategoryTheory RibbonGraphs StandardProjection

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Reconstruction on complete slices supplies the slide and the belt for
every ordered pair of coupon boundaries and every coupon label. -/
theorem CouponModels.of_reconstruction (M : RibbonGraphCategoryData C)
    (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
      cast (M.same s t).symm d.realization = M.evalInGeom d.readWord) : CouponModels M := by
  apply CouponModels.of_block_moves
  · intro i s
    cases i with
    | neg => exact (BundleTwist.fullTwist_model M h .neg s).evalInGeom_eq M
    | pos => exact (BundleTwist.fullTwist_model M h .pos s).evalInGeom_eq M
  · intro s t f i V
    exact (CouponSlide.evalInGeom_slide_iff M f i V).mp
      (CouponSlide.evalInGeom_slide_of_reconstruction (.down V) i f M h)

/-- With reconstruction, any derivation in the full word presentation
preserves the isotopy class of the actual colored surface. -/
theorem realization_eq_of_wordEquiv_of_reconstruction (M : HasRibbonGraphCategory C)
    (h : ∀ {s t} {G : ColoredRibbonSurface C s t} {P : StandardProjection G} (d : P.SlicedProjection),
      cast (M.some.same s t).symm d.realization = M.evalInGeom d.readWord)
    {s t : List (SignedColor C)} {G H : ColoredRibbonSurface C s t} {D : StandardProjection G}
    {E : StandardProjection H} (d : D.SlicedProjection) (e : E.SlicedProjection)
    (hw : WordEquiv true d.readWord e.readWord) : d.realization = e.realization := by
  have sound := (wordEquiv_sound_iff M).mpr
    ⟨MoveReconstructions.of_reconstruction M.some h, CouponModels.of_reconstruction M.some h⟩ hw
  exact (cast_inj _).mp ((h d).trans (sound.trans (h e).symm))

end Turaev94.RibbonWord
