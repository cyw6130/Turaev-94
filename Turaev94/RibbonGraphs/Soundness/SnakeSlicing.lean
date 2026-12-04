/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.SnakeEvents
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedReading
public import Turaev94.RibbonGraphs.Soundness.MixedCrossing

/-!
# Reading the two planar snake drawings

The full singular fiber supplies the ordinary strand in each event strip.
Its side at the upper event is the opposite of its side at the lower event.
The directed tangent at each extremum selects the standard cup or cap.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Snake

open CategoryTheory MonoidalCategory Set StandardProjection RibbonWord SignedColor
open scoped Classical

noncomputable section

variable {R : ℝ} (L : Curl.Levels R)
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] (a : SignedColor C)

theorem location_point (z : ℝ) (hz) : (tangle R a).val.surface.location (point R a z hz) =
    (coreAbscissa R (strandStart a) z,coreHeight R z) := projectedCore R a z

theorem ordinary_height (b : Base) :
    coreHeight R (embedTime (ordinaryTime L b)) = eventHeight L b := by
  rw [coreHeight_eq,localTime_embedTime]
  apply congrArg embedTime
  cases b
  · exact L.ordinary_height
  · exact (L.peak_fiber (ordinaryTime_mem L .top)).mpr (.inl rfl)

theorem critical_height (b : Base) :
    coreHeight R (embedTime (criticalTime L b)) = eventHeight L b := by
  rw [coreHeight_eq,localTime_embedTime]; rfl

theorem singular_fiber (b : Base) (p : (tangle R a).val.surface.CorePoint)
    (h : ((tangle R a).val.surface.location p).2 = eventHeight L b) :
    p = ordinary L a b ∨ p = critical L a b := by
  obtain ⟨z,hz,rfl⟩ := point_eta R a p
  rw [location_point] at h
  change coreHeight R z = eventHeight L b at h
  rw [coreHeight_eq] at h
  have eq := embedTime_strictMono.injective h
  have hb := HeightShift.height_mem (R*Twist.sine 1 (criticalTime L b)) (Ioo_subset_Icc_self (criticalTime_mem L b))
  change Curl.coreZ R (criticalTime L b) ∈ Icc 0 1 at hb
  have ht : localTime z ∈ Icc 0 1 := by
    by_contra he
    have outside : localTime z ≤ 0 ∨ 1 ≤ localTime z := by
      contrapose! he
      exact ⟨he.1.le,he.2.le⟩
    rw [coreZ_outside _ _ outside] at eq
    exact he (eq ▸ hb)
  have casesTime : localTime z = ordinaryTime L b ∨ localTime z = criticalTime L b := by
    cases b
    · exact (L.valley_fiber ht).mp eq
    · exact (L.peak_fiber ht).mp eq
  rcases casesTime with h|h
  · left
    obtain rfl := (embedTime_localTime z).symm.trans (congrArg embedTime h)
    rfl
  · right
    obtain rfl := (embedTime_localTime z).symm.trans (congrArg embedTime h)
    rfl

def eventX (b : Base) := coreAbscissa R (strandStart a) (embedTime (criticalTime L b))

theorem event_sides (b : Base) : (feature L a b).event.left (projection R a) = eventX L a b ∧
    (feature L a b).event.right (projection R a) = eventX L a b := by
  have h := congrArg Prod.fst (projectedCore R a (embedTime (criticalTime L b)))
  cases b <;> exact ⟨h,h⟩

theorem ordinary_side (b : Base) :
    let x := ((tangle R a).val.surface.location (ordinary L a b)).1
    let y := eventX L a b
    if strandStart a = b then x < y else y < x := by
  have h := coreAbscissa_sub_of_height_eq R (strandStart a)
    ((ordinary_height L b).trans (critical_height L b).symm)
  dsimp only
  rw [ordinary,location_point]
  have low : embedTime (ordinaryTime L .bottom) < embedTime (criticalTime L .bottom) := by
    apply embedTime_strictMono
    dsimp [ordinaryTime,criticalTime]
    linarith [L.ordinary_mem.2,L.cross_mem.2,L.peak_mem.2]
  have high : embedTime (criticalTime L .top) < embedTime (ordinaryTime L .top) := by
    apply embedTime_strictMono
    dsimp [ordinaryTime,criticalTime]
    linarith [L.ordinary_mem.2,L.cross_mem.2,L.peak_mem.2]
  unfold eventX
  cases b <;> cases e : strandStart a <;> simp only [e,handed,one_mul,neg_one_mul,ite_true,
    ite_false,reduceCtorEq] at h ⊢ <;> linarith

theorem ordinary_regular (b : Base) : ((tangle R a).val.surface.tangent (ordinary L a b)).2 ≠ 0 := by
  rw [ordinary,tangent]
  exact (ordinary_deriv L b).ne'

theorem ordinary_color (b : Base) :
    regularColor (tangle R a).val (ordinary L a b) (ordinary_regular L a b) = a := by
  unfold regularColor
  have pos : 0 < ((tangle R a).val.surface.tangent (ordinary L a b)).2 := by
    rw [ordinary,tangent]; exact ordinary_deriv L b
  cases a with
  | down V =>
    change (if 0 < (-1:ℝ)*_ then _ else _) = _
    rw [ite_eq_right (by linarith)]
    rfl
  | up V =>
    change (if 0 < (1:ℝ)*_ then _ else _) = _
    rw [ite_eq_left (by linarith)]
    rfl

theorem read_minimum :
    (feature L a .bottom).read = ⟨_,_,cup (RibbonGraphs.strandColor a)⟩ := by
  have ht : ((tangle R a).val.surface.tangent (critical L a .bottom)).1 = -handed (strandStart a) := by
    rw [critical,tangent]; exact deriv_coreAbscissa_of_horizontal R _ (critical_deriv L _)
  have he : (tangle R a).val.surface.direction (critical L a .bottom).1 = -handed (strandStart a) := by
    cases a with
    | down => rfl
    | up => exact (neg_neg (1:ℝ)).symm
  dsimp only [feature,LocalFeature.read]
  erw [ite_eq_left (by rw [ht,he]; cases a <;> norm_num [RibbonGraphs.strandStart,handed])]
  rfl

theorem read_maximum :
    (feature L a .top).read = ⟨_,_,cap (RibbonGraphs.strandColor a)⟩ := by
  have ht : ((tangle R a).val.surface.tangent (critical L a .top)).1 = -handed (strandStart a) := by
    rw [critical,tangent]; exact deriv_coreAbscissa_of_horizontal R _ (critical_deriv L _)
  have he : (tangle R a).val.surface.direction (critical L a .top).1 = -handed (strandStart a) := by
    cases a with
    | down => rfl
    | up => exact (neg_neg (1:ℝ)).symm
  dsimp only [feature,LocalFeature.read]
  erw [ite_eq_left (by rw [ht,he]; cases a <;> norm_num [RibbonGraphs.strandStart,handed])]
  rfl

def context (b : Base) (A : Set ℝ) (ha : eventX L a b ∉ A) :
    CutContext (tangle R a).val (eventHeight L b) A := by
  let q := ordinary L a b
  let G := (tangle R a).val.surface
  refine {points := if (G.location q).1 ∈ A then [q] else [],complete := ?_,ordered := ?_,regular := ?_}
  · intro p
    have hf (he : (G.location p).2 = eventHeight L b) (hx : (G.location p).1 ∈ A) : p = q := by
      rcases singular_fiber L a b p he with h|rfl
      · exact h
      · have ex : (G.location (critical L a b)).1 = eventX L a b := congrArg Prod.fst (location_point a _ _)
        exact (ha (ex ▸ hx)).elim
    split
    · rename_i hx
      simp only [List.mem_singleton]
      exact ⟨fun e ↦ e ▸ ⟨(congrArg Prod.snd (location_point a _ _)).trans (ordinary_height L b),hx⟩,
        fun h ↦ hf h.1 h.2⟩
    · rename_i hx
      simp only [List.not_mem_nil,false_iff,not_and]
      exact fun he x ↦ hx (hf he x ▸ x)
  · split <;> simp
  · intro p hp
    split at hp
    · obtain rfl := List.mem_singleton.mp hp
      exact ordinary_regular L a b
    · exact (List.not_mem_nil hp).elim

theorem context_colors (b : Base) (A : Set ℝ) (ha) :
    (context L a b A ha).colors = if ((tangle R a).val.surface.location (ordinary L a b)).1 ∈ A
      then [a] else [] := by
  split
  · rename_i hx
    have h : (context L a b A ha).points = [ordinary L a b] := by simp [context,hx]
    have eq {z B} (S : CutContext (tangle R a).val z B) (hh : S.points = [ordinary L a b]) :
        S.colors = [a] := by
      obtain ⟨l,hc,ho,hr⟩ := S
      dsimp only at hh
      subst l
      simp [CutContext.colors,List.attach_cons,ordinary_color]
    exact eq _ h
  · rename_i hx
    simp [CutContext.colors,context,hx]

def contextAt (b : Base) (side : ℝ → Set ℝ) (hs : ∀ x, x ∉ side x)
    {z x : ℝ} (hz : z = eventHeight L b) (hx : x = eventX L a b) : CutContext (tangle R a).val z (side x) := by
  subst z x
  exact context L a b _ (hs _)

theorem contextAt_colors (b : Base) (side : ℝ → Set ℝ) (hs : ∀ x, x ∉ side x)
    {z x : ℝ} (hz : z = eventHeight L b) (hx : x = eventX L a b) :
    (contextAt L a b side hs hz hx).colors =
      if ((tangle R a).val.surface.location (ordinary L a b)).1 ∈ side (eventX L a b) then [a] else [] := by
  subst z x
  exact context_colors L a b _ (hs _)

def slice (b : Base) : HorizontalSlice (projection R a) :=
  let hz := event_heights L a b
  let hx := event_sides L a b
  let hm : ((feature L a b).event.lower (projection R a)+(feature L a b).event.upper (projection R a))/2 =
    eventHeight L b := by rw [hz.1,hz.2]; ring
  ⟨feature L a b,contextAt L a b Iio lt_irrefl hm hx.1,contextAt L a b Ioi lt_irrefl hm hx.2⟩

theorem slice_colors (b : Base) :
    (slice L a b).leftContext.colors = (if strandStart a = b then [a] else []) ∧
    (slice L a b).rightContext.colors = (if strandStart a = b then [] else [a]) := by
  dsimp only [slice]
  erw [contextAt_colors,contextAt_colors]
  have h := ordinary_side L a b
  by_cases e : strandStart a = b
  · simp only [e,ite_true] at h ⊢
    exact ⟨ite_eq_left h,ite_eq_right h.not_gt⟩
  · simp only [e,ite_false] at h ⊢
    exact ⟨ite_eq_right h.not_gt,ite_eq_left h⟩

end

end Turaev94.RibbonGraphs.Snake
