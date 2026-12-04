/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.HeightContinuation
public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation

/-!
# Stability of the letters read at moving core parameters

At a regular cut the signed color is locally constant. At a transverse crossing
both signed colors and the order of the two height slopes are locally constant,
so the actual local feature reads the same crossing word. At a Morse extremum
the direction of the horizontal tangent determines the cup or cap. These
neighborhoods are in time and parameter space, so they apply to any local
continuation of the feature.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter CategoryTheory StandardProjection
open scoped Topology ContDiff

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (I : AmbientIsotopy) (G : ColoredRibbonSurface C s t)

/-- A colored time slice with the parametrizations transported by the given isotopy. -/
abbrev timeSurface (τ : ℝ) (hτ : τ ∈ Icc 0 1) (hc : (I.atTime τ hτ).Collared) :=
  (I.atTime τ hτ).mapColoredSurface G hc

/-- The velocity in the picture plane along the smooth extension of a moving core. -/
def pictureVelocity (r : G.surface.Strand) : ℝ × ℝ → ℝ × ℝ :=
  strandDeriv (picture ∘ I.movingCore G.surface r)

theorem contDiff_pictureVelocity (r : G.surface.Strand) : ContDiff ℝ ∞ (I.pictureVelocity G r) := by
  apply contDiff_strandDeriv
  exact (I.contDiff_movingCore G.surface r).fst.prodMk (I.contDiff_movingCore G.surface r).snd.snd

theorem tangent_timeSurface {τ : ℝ} {hτ hc}
    (p : (I.timeSurface G τ hτ hc).surface.CorePoint) :
    (I.timeSurface G τ hτ hc).surface.tangent p = I.pictureVelocity G p.1 (τ, p.2.val) := by
  apply congrArg (fun f : ℝ → ℝ × ℝ ↦ deriv f p.2.val)
  funext z
  obtain ⟨r | r, u⟩ := p <;> exact congrArg picture (I.atTime_endpoint τ hτ _)

private theorem pos_iff_near {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, (0 < f y ↔ 0 < f x) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · filter_upwards [hf.eventually_lt continuousAt_const hn] with y hy
    exact iff_of_false hy.not_gt hn.not_gt
  · filter_upwards [continuousAt_const.eventually_lt hf hp] with y hy
    exact iff_of_true hy hp

private theorem direction_ne_zero (r : G.surface.Strand) : G.surface.direction r ≠ 0 := by
  cases r <;> simp only [RibbonSurface.direction] <;> split <;> norm_num

private theorem direction_timeSurface {τ : ℝ} {hτ hc} (r : G.surface.Strand) :
    (I.timeSurface G τ hτ hc).surface.direction r = G.surface.direction r := by cases r <;> rfl

private theorem color_timeSurface {τ : ℝ} {hτ hc} (r : G.surface.Strand) :
    StandardProjection.strandColor (I.timeSurface G τ hτ hc) r = StandardProjection.strandColor G r := by cases r <;> rfl

/-- Every regular cut point near the marked parameter on the same strand has
the same signed color, even when the height of the cut varies. -/
theorem eventually_regularColor_eq {τ : ℝ} {hτ hc}
    (p : (I.timeSurface G τ hτ hc).surface.CorePoint)
    (hp : ((I.timeSurface G τ hτ hc).surface.tangent p).2 ≠ 0) :
    ∀ᶠ x in 𝓝 (τ, p.2.val), ∀ (ht : x.1 ∈ Icc 0 1) (hcoll : (I.atTime x.1 ht).Collared)
      (hu : x.2 ∈ (I.timeSurface G x.1 ht hcoll).surface.coreDomain p.1),
      let H := I.timeSurface G x.1 ht hcoll
      let q : H.surface.CorePoint := ⟨p.1, x.2, hu⟩
      ∀ hq, regularColor H q hq = regularColor (I.timeSurface G τ hτ hc) p hp := by
  rw [I.tangent_timeSurface] at hp
  have near := pos_iff_near (continuousAt_const.mul
    (I.contDiff_pictureVelocity G p.1).continuous.continuousAt.snd)
    (mul_ne_zero (direction_ne_zero G p.1) hp)
  filter_upwards [near] with x hx ht hcoll hu
  dsimp only
  intro hq
  simp only [regularColor, I.tangent_timeSurface G]
  erw [I.direction_timeSurface G (hc := hcoll) p.1, I.direction_timeSurface G (hc := hc) p.1,
    I.color_timeSurface G (hc := hcoll) p.1, I.color_timeSurface G (hc := hc) p.1]
  exact if_congr hx rfl rfl

/-- Transverse crossings with regular height keep their entire typed generator
on a neighborhood of the two parameters and time. -/
theorem eventually_crossing_read_eq {τ : ℝ} {hτ hc}
    (p q : (I.timeSurface G τ hτ hc).surface.CorePoint)
    (ho : (I.timeSurface G τ hτ hc).surface.Overcrossing p q)
    (hp : ((I.timeSurface G τ hτ hc).surface.tangent p).2 ≠ 0)
    (hq : ((I.timeSurface G τ hτ hc).surface.tangent q).2 ≠ 0)
    (htr : pictureArea ((I.timeSurface G τ hτ hc).surface.tangent p)
      ((I.timeSurface G τ hτ hc).surface.tangent q) ≠ 0) :
    ∀ᶠ x : ℝ × (ℝ × ℝ) in 𝓝 (τ, p.2.val, q.2.val),
      ∀ (ht : x.1 ∈ Icc 0 1) (hcoll : (I.atTime x.1 ht).Collared)
        (hu : x.2.1 ∈ (I.timeSurface G x.1 ht hcoll).surface.coreDomain p.1)
        (hv : x.2.2 ∈ (I.timeSurface G x.1 ht hcoll).surface.coreDomain q.1),
        let H := I.timeSurface G x.1 ht hcoll
        let a : H.surface.CorePoint := ⟨p.1, x.2.1, hu⟩
        let b : H.surface.CorePoint := ⟨q.1, x.2.2, hv⟩
        ∀ h hab hba, (LocalFeature.crossing a b h hab hba).read =
          (LocalFeature.crossing p q ho hp hq).read := by
  let x₀ : ℝ × (ℝ × ℝ) := (τ, p.2.val, q.2.val)
  let π₁ (x : ℝ × (ℝ × ℝ)) := (x.1, x.2.1)
  let π₂ (x : ℝ × (ℝ × ℝ)) := (x.1, x.2.2)
  have h₁ : ContinuousAt π₁ x₀ := continuousAt_fst.prodMk continuousAt_snd.fst
  have h₂ : ContinuousAt π₂ x₀ := continuousAt_fst.prodMk continuousAt_snd.snd
  have cp := h₁ (I.eventually_regularColor_eq G p hp)
  have cq := h₂ (I.eventually_regularColor_eq G q hq)
  let v := I.pictureVelocity G p.1 ∘ π₁
  let w := I.pictureVelocity G q.1 ∘ π₂
  have hv : ContinuousAt v x₀ := (I.contDiff_pictureVelocity G p.1).continuous.continuousAt.comp h₁
  have hw : ContinuousAt w x₀ := (I.contDiff_pictureVelocity G q.1).continuous.continuousAt.comp h₂
  rw [I.tangent_timeSurface] at hp hq
  rw [I.tangent_timeSurface, I.tangent_timeSurface] at htr
  have distinct : (v x₀).1 / (v x₀).2 ≠ (w x₀).1 / (w x₀).2 := by
    intro he
    exact htr (sub_eq_zero.mpr ((div_eq_div_iff hp hq).mp he |>.trans (mul_comm ..)))
  have c := pos_iff_near ((hv.fst.div hv.snd hp).sub (hw.fst.div hw.snd hq))
    (sub_ne_zero.mpr distinct)
  filter_upwards [cp, cq, c] with x hcp hcq hx ht hcoll hu hw'
  dsimp only
  intro ho' hp' hq'
  simp only [LocalFeature.read]
  rw [hcp ht hcoll hu hp', hcq ht hcoll hw' hq']
  simp only [I.tangent_timeSurface]
  simp only [Pi.sub_apply, Pi.div_apply, sub_pos] at hx
  exact if_congr hx rfl rfl

/-- At a height extremum, a regular picture tangent has nonzero horizontal
component. Its oriented sign is locally constant, fixing the choice between
the two cups at a minimum and between the two caps at a maximum. -/
theorem eventually_extremum_read_eq {τ : ℝ} {hτ hc}
    (p : (I.timeSurface G τ hτ hc).surface.CorePoint)
    (hp : ((I.timeSurface G τ hτ hc).surface.tangent p).1 ≠ 0) :
    ∀ᶠ x in 𝓝 (τ, p.2.val), ∀ (ht : x.1 ∈ Icc 0 1) (hcoll : (I.atTime x.1 ht).Collared)
      (hu : x.2 ∈ (I.timeSurface G x.1 ht hcoll).surface.coreDomain p.1),
      let H := I.timeSurface G x.1 ht hcoll
      let q : H.surface.CorePoint := ⟨p.1, x.2, hu⟩
      (∀ h h', (LocalFeature.minimum q h).read = (LocalFeature.minimum p h').read) ∧
      (∀ h h', (LocalFeature.maximum q h).read = (LocalFeature.maximum p h').read) := by
  rw [I.tangent_timeSurface] at hp
  have near := pos_iff_near (continuousAt_const.mul
    (I.contDiff_pictureVelocity G p.1).continuous.continuousAt.fst)
    (mul_ne_zero (direction_ne_zero G p.1) hp)
  filter_upwards [near] with x hx ht hcoll hu
  dsimp only
  constructor <;> intro h h' <;> simp only [LocalFeature.read, I.tangent_timeSurface G]
  all_goals
    erw [I.direction_timeSurface G (hc := hcoll) p.1, I.direction_timeSurface G (hc := hc) p.1,
      I.color_timeSurface G (hc := hcoll) p.1, I.color_timeSurface G (hc := hc) p.1]
    exact if_congr hx rfl rfl

end

end Turaev94.RibbonGraphs.AmbientIsotopy
