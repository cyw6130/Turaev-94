/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackEvents
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSlicing

/-!
# Reading the ordered neighbors of a compressed event
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StackHalf

open Set CategoryTheory StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t a b : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    {K : ColoredRibbonSurface C a b} {D : StandardProjection G} {E : StandardProjection H}
    {plane : Base} {o m : ℝ} (M : StackHalf D K plane o m)

variable {z : ℝ} {A : Set ℝ} (hz : z ∈ Icc (0:ℝ) 1) (far : m < plane.atDistance z)

/-- On a level outside the joining collar the entire ordered fiber is carried by its original half. -/
def cut (X : CutContext G z A) : CutContext K (o+z/2) A where
  points := X.points.map M.point
  complete q := by
    rw [List.mem_map]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨lev,inc⟩ := (X.complete p).mp hp
      exact ⟨by rw [(M.compare p).level,lev],(M.width p (lev ▸ far)) ▸ inc⟩
    · rintro ⟨lev,inc⟩
      obtain ⟨p,rfl⟩ := M.fiber _ hz far q lev
      have hp : (G.surface.location p).2 = z := by linarith [(M.compare p).level]
      exact ⟨p,(X.complete p).mpr ⟨hp,(M.width p (hp ▸ far)) ▸ inc⟩,rfl⟩
  ordered := by
    rw [List.pairwise_map]
    apply X.ordered.imp_of_mem
    intro p q hp hq h
    rw [M.width p (((X.complete p).mp hp).1 ▸ far),M.width q (((X.complete q).mp hq).1 ▸ far)]
    exact h
  regular p hp := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (M.compare q).critical_iff.not.mpr (X.regular q hq)

theorem cut_colors (X : CutContext G z A) : (M.cut hz far X).colors = X.colors := by
  simp only [CutContext.colors_eq_map,cut,List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,(M.compare p).sign_height,(M.compare p).color]

variable (hg : D.IsGeneric)

def feature : LocalFeature G → LocalFeature K
  | .crossing p q h hp hq => .crossing _ _ (M.overcrossing h)
      ((M.compare p).critical_iff.not.mpr hp) ((M.compare q).critical_iff.not.mpr hq)
  | .minimum p h => .minimum _ ((M.compare p).minimum_of_minimum hg h)
  | .maximum p h => .maximum _ ((M.compare p).maximum_of_maximum hg h)
  | .coupon i => .coupon (M.coupon i)

theorem feature_event (F : LocalFeature G) : (M.feature hg F).event = M.event F.event := by cases F <;> rfl

theorem feature_read (F : LocalFeature G) : (M.feature hg F).read = F.read := by
  cases F with
  | minimum p h =>
    have far := M.away (.minimum p) h _ ⟨le_rfl,le_rfl⟩
    simp only [feature,LocalFeature.read,(M.compare p).sign_width far]
    erw [(M.compare p).color]
  | maximum p h =>
    have far := M.away (.maximum p) h _ ⟨le_rfl,le_rfl⟩
    simp only [feature,LocalFeature.read,(M.compare p).sign_width far]
    erw [(M.compare p).color]
  | coupon i =>
    exact LocalFeature.coupon_read_eq _ _ ((M.coupon_data i).boundary .bottom).symm
      ((M.coupon_data i).boundary .top).symm (M.coupon_data i).color.symm
  | crossing p q h hp hq =>
    obtain ⟨fp,fq⟩ := M.crossing_far h
    have reg (r : G.surface.CorePoint) (u v) : regularColor K (M.point r) u = regularColor G r v := by
      simp only [regularColor,(M.compare r).sign_height,(M.compare r).color]
    dsimp only [feature,LocalFeature.read]
    erw [reg p _ hp,reg q _ hq]
    simp only [(M.compare p).slope fp,(M.compare q).slope fq,mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]

variable {P : StandardProjection K}
    (frames : ∀ i, P.frame (M.coupon i) = (D.frame i).compress o)

include hg frames in
theorem exists_strip_transport (S : HorizontalSlice D) :
    ∃ T : HorizontalSlice P, StripTransport M.event S T := by
  let e := S.feature.event
  let z := (e.lower D+e.upper D)/2
  have h := S.feature.occurs
  have le : e.lower D ≤ e.upper D := by
    cases e with
    | coupon i => exact (D.frame i).height_pos.le
    | _ => exact le_rfl
  have mid : z ∈ Icc (e.lower D) (e.upper D) := ⟨by dsimp [z]; linarith,by dsimp [z]; linarith⟩
  have hi := e.heights_interior D h
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨hi.1.1.le.trans mid.1,mid.2.trans hi.2.2.le⟩
  have far := M.away e h z mid
  obtain ⟨lo,up⟩ := M.levels frames e
  obtain ⟨l,r⟩ := M.widths frames e h
  have level : o+z/2 = (((M.feature hg S.feature).event.lower P)+((M.feature hg S.feature).event.upper P))/2 := by
    rw [M.feature_event]
    change _ = ((M.event e).lower P+(M.event e).upper P)/2
    rw [lo,up]; dsimp [z]; ring
  have left : Iio (S.feature.event.left D) = Iio ((M.feature hg S.feature).event.left P) := by
    rw [M.feature_event]; exact congrArg Iio l.symm
  have right : Ioi (S.feature.event.right D) = Ioi ((M.feature hg S.feature).event.right P) := by
    rw [M.feature_event]; exact congrArg Ioi r.symm
  let T : HorizontalSlice P := ⟨M.feature hg S.feature,
    HeightShift.Deformation.castCut level left (M.cut hz far S.leftContext),
    HeightShift.Deformation.castCut level right (M.cut hz far S.rightContext)⟩
  exact ⟨T,M.feature_event hg _,M.feature_read hg _,
    (HeightShift.Deformation.castCut_colors ..).trans (M.cut_colors hz far S.leftContext),
    (HeightShift.Deformation.castCut_colors ..).trans (M.cut_colors hz far S.rightContext)⟩

end

end Turaev94.RibbonGraphs.StackHalf
