/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBendWidth
public import Turaev94.RibbonGraphs.Isotopy
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Reparameterizing the width of an oriented band
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.SlicedBend

open RibbonGraphs Set
open scoped ContDiff

noncomputable section

/-- The change of transverse coordinate. Each horizontal parameter interval is
mapped increasingly onto itself. -/
def coordinates (p : ℝ × ℝ) := (width p.2 p.1, p.2)

private theorem smooth_width : ContDiff ℝ ∞ (fun p : ℝ × ℝ => width p.2 p.1) := by
  unfold width weight
  have hn := Bend.smooth_normalizer
  fun_prop

theorem smooth_coordinates : ContDiff ℝ ∞ coordinates := smooth_width.prodMk contDiff_snd

theorem coordinates_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) : coordinates p ∈ unitSquare :=
  ⟨width_image hp.2 ▸ mem_image_of_mem _ hp.1, hp.2⟩

theorem coordinates_surj {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    ∃ q ∈ unitSquare, coordinates q = p := by
  obtain ⟨x, hx, he⟩ := (width_image hp.2).symm ▸ hp.1
  exact ⟨(x,p.2), ⟨hx,hp.2⟩, Prod.ext he rfl⟩

theorem coordinates_inj : InjOn coordinates unitSquare := by
  rintro ⟨s,t⟩ h ⟨r,u⟩ k e
  obtain rfl : t = u := congrArg Prod.snd e
  exact Prod.ext ((width_strictMono h.2).injOn h.1 k.1 (congrArg Prod.fst e)) rfl

private theorem differential_columns (p : ℝ × ℝ) :
    fderiv ℝ coordinates p (1,0) = (widthSlope p.2 p.1, 0) ∧
    ∃ b : ℝ, fderiv ℝ coordinates p (0,1) = (b,1) := by
  obtain ⟨s,t⟩ := p
  have h := (smooth_coordinates.differentiable (by decide) (s,t)).hasFDerivAt
  have along := (smooth_width.comp (contDiff_const.prodMk contDiff_id :
    ContDiff ℝ ∞ (fun v : ℝ => (s,v)))).differentiable (by decide) t
  constructor
  · exact (h.comp_hasDerivAt (l := coordinates) s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t))).unique
      (HasDerivAt.prodMk (hasDerivAt_width t s) (hasDerivAt_const s t))
  · exact ⟨_, (h.comp_hasDerivAt (l := coordinates) t (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t))).unique
      (HasDerivAt.prodMk along.hasDerivAt (hasDerivAt_id t))⟩

private theorem volume_columns (L : (ℝ × ℝ) →L[ℝ] Space) (a b : ℝ) (v : Space) :
    orientedVolume (L (a,0)) (L (b,1)) v =
      a * orientedVolume (L (1,0)) (L (0,1)) v := by
  rw [show (a, (0:ℝ)) = a • ((1,0) : ℝ × ℝ) by simp,
    show (b, (1:ℝ)) = b • ((1,0) : ℝ × ℝ) + (0,1) by simp, map_smul, map_add, map_smul]
  simp only [orientedVolume, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  ring

theorem volume_reparam (B : Band) (p : ℝ × ℝ) (v : Space) :
    orientedVolume (fderiv ℝ (B.param ∘ coordinates) p (1,0))
      (fderiv ℝ (B.param ∘ coordinates) p (0,1)) v =
    widthSlope p.2 p.1 * orientedVolume (fderiv ℝ B.param (coordinates p) (1,0))
      (fderiv ℝ B.param (coordinates p) (0,1)) v := by
  obtain ⟨hu,b,hv⟩ := differential_columns p
  rw [fderiv_comp p (B.smooth.differentiable (by decide) _) (smooth_coordinates.differentiable (by decide) _)]
  simp only [ContinuousLinearMap.comp_apply, hu, hv]
  exact volume_columns _ _ _ _

/-- The same directed rectangle with a new transverse coordinate. -/
def reparamBand (B : Band) : Band where
  param := B.param ∘ coordinates
  smooth := B.smooth.comp smooth_coordinates
  immersion p hp := by
    rw [fderiv_comp p (B.smooth.differentiable (by decide) _) (smooth_coordinates.differentiable (by decide) _)]
    apply (B.immersion _ (coordinates_mem hp)).comp
    obtain ⟨hu,b,hv⟩ := differential_columns p
    let L := fderiv ℝ coordinates p
    have form (q : ℝ × ℝ) : L q = q.1 • L (1,0) + q.2 • L (0,1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    intro x y h
    change L x = L y at h
    rw [form x, form y, show L (1,0) = _ from hu, show L (0,1) = _ from hv] at h
    have ht : x.2 = y.2 := by simpa using congrArg Prod.snd h
    apply Prod.ext _ ht
    exact mul_right_cancel₀ (widthSlope_pos hp.2 hp.1).ne' (by simpa [ht] using congrArg Prod.fst h)
  embedding p hp q hq h := coordinates_inj hp hq (B.embedding (coordinates_mem hp) (coordinates_mem hq) h)
  start := B.start

theorem support_reparam (B : Band) : (reparamBand B).support = B.support := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨coordinates p, coordinates_mem hp, rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,hq,rfl⟩ := coordinates_surj hp
    exact ⟨q,hq,rfl⟩

theorem base_reparam (B : Band) (e : Base) : (reparamBand B).base e = B.base e := by
  have he : e.coordinate ∈ Icc (0:ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
  change (fun x => B.param (width e.coordinate x, e.coordinate)) '' Icc 0 1 = _
  rw [← image_image (g := fun x => B.param (x,e.coordinate)) (f := width e.coordinate), width_image he]
  rfl

theorem orientedSupport_reparam (B : Band) : (reparamBand B).orientedSupport = B.orientedSupport := by
  ext x
  constructor
  · rintro ⟨p,hp,he,hv⟩
    exact ⟨coordinates p, coordinates_mem hp, he, (mul_pos_iff_of_pos_left
      (widthSlope_pos hp.2 hp.1)).mp ((volume_reparam B p x.2) ▸ hv)⟩
  · rintro ⟨p,hp,he,hv⟩
    obtain ⟨q,hq,rfl⟩ := coordinates_surj hp
    exact ⟨q,hq,he,(volume_reparam B q x.2).symm ▸ mul_pos (widthSlope_pos hq.2 hq.1) hv⟩

end

end Turaev94.RibbonGraphs.SlicedBend
