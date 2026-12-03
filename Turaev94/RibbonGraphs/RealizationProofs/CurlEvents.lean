/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlProjection

/-!
# The three events in a signed curl

The event order is minimum, crossing, maximum. Their ordinary neighbors respectively
lie to the right, left and right. At the crossing the slope comparison distinguishes
the two signs of the downward crossing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Curl

open Set CategoryTheory StandardProjection SignedColor

noncomputable section

inductive FeatureKind
  | minimum | crossing | maximum
  deriving DecidableEq

namespace Drawing

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s : CrossingSign} (D : Drawing s) (V : C)

def feature : FeatureKind → LocalFeature (D.tangle V).val
  | .minimum => .minimum _ ((D.minimum_iff V _).mpr rfl)
  | .maximum => .maximum _ ((D.maximum_iff V _).mpr rfl)
  | .crossing => .crossing _ _ (D.crossing_occurs V)
      (by cases s <;> first | exact (D.late_velocity V).2.ne' | exact (D.early_velocity V).2.ne')
      (by cases s <;> first | exact (D.late_velocity V).2.ne' | exact (D.early_velocity V).2.ne')

theorem occurs_iff (e : Event (D.tangle V).val) : e.Occurs ↔ ∃ k, e = (D.feature V k).event := by
  constructor
  · intro h
    cases e with
    | minimum p => exact ⟨.minimum,congrArg Event.minimum ((D.minimum_iff V p).mp h)⟩
    | maximum p => exact ⟨.maximum,congrArg Event.maximum ((D.maximum_iff V p).mp h)⟩
    | crossing p q =>
      obtain ⟨rfl,rfl⟩ := (D.crossing_iff V p q).mp h
      exact ⟨.crossing,rfl⟩
    | coupon q => exact q.elim0
  · rintro ⟨k,rfl⟩
    exact (D.feature V k).occurs

def eventZ : FeatureKind → ℝ
  | .minimum => coreZ D.radius (1-D.levels.peak)
  | .crossing => 1/2
  | .maximum => coreZ D.radius D.levels.peak

def eventX : FeatureKind → ℝ
  | .minimum | .maximum => coreX D.radius D.levels.peak
  | .crossing => coreX D.radius D.levels.cross

theorem event_location (k : FeatureKind) :
    let e := (D.feature V k).event
    e.lower (D.projection V) = D.eventZ k ∧ e.upper (D.projection V) = D.eventZ k ∧
    e.left (D.projection V) = D.eventX k ∧ e.right (D.projection V) = D.eventX k := by
  cases k <;> cases s <;>
    simp [feature,LocalFeature.event,Event.lower,Event.upper,Event.left,Event.right,
      low,high,early,late,over,eventX,eventZ,location,coreX_reflect,coreZ_reflect _ D.levels.cross_dom,
      D.levels.cross_height]
  norm_num

theorem ordered_levels : D.eventZ .minimum < D.eventZ .crossing ∧ D.eventZ .crossing < D.eventZ .maximum :=
  ⟨D.levels.valley_below_half,D.levels.peak_above_half⟩

theorem generic : (D.projection V).IsGeneric where
  finite := by
    have h : {e : Event (D.tangle V).val | e.Occurs} ⊆
        {(D.feature V .minimum).event,(D.feature V .crossing).event,(D.feature V .maximum).event} := by
      intro e he
      obtain ⟨k,rfl⟩ := (D.occurs_iff V e).mp he
      cases k <;> simp
    exact (Set.toFinite _).subset h
  isolated e f he hf hne := by
    obtain ⟨k,rfl⟩ := (D.occurs_iff V e).mp he
    obtain ⟨l,rfl⟩ := (D.occurs_iff V f).mp hf
    rw [(D.event_location V k).2.1,(D.event_location V l).1,(D.event_location V l).2.1,(D.event_location V k).1]
    obtain ⟨a,b⟩ := D.ordered_levels
    cases k <;> cases l <;> first | exact (hne rfl).elim | exact .inl a | exact .inl b | exact .inl (a.trans b) | exact .inr a | exact .inr b | exact .inr (a.trans b)
  critical_extremum p h := by
    obtain ⟨x,hx,rfl⟩ := D.point_eta p
    rw [tangent] at h
    rcases D.critical hx h with e|e
    · exact .inr ((D.maximum_iff V _).mpr (D.point_inj.mpr e))
    · exact .inl ((D.minimum_iff V _).mpr (D.point_inj.mpr e))
  min_nondegenerate p h := by
    obtain rfl := (D.minimum_iff V p).mp h
    change 0 < deriv (deriv ((D.tangle V).val.surface.heightFunction (.inl (0 : Fin 1)))) (1-D.levels.peak)
    rw [heightFunction]
    exact D.levels.valley_second
  max_nondegenerate p h := by
    obtain rfl := (D.maximum_iff V p).mp h
    change deriv (deriv ((D.tangle V).val.surface.heightFunction (.inl (0 : Fin 1)))) D.levels.peak < 0
    rw [heightFunction]
    exact D.levels.peak_second

theorem color_of_positive (p : (D.tangle V).val.surface.CorePoint) (hp : 0 < ((D.tangle V).val.surface.tangent p).2) :
    regularColor (D.tangle V).val p hp.ne' = down V := by
  obtain ⟨x,hx,rfl⟩ := D.point_eta p
  unfold regularColor
  change (if 0 < (-1:ℝ) * _ then _ else _) = _
  rw [ite_eq_right (by linarith)]
  rfl

theorem color_of_negative (p : (D.tangle V).val.surface.CorePoint) (hp : ((D.tangle V).val.surface.tangent p).2 < 0) :
    regularColor (D.tangle V).val p hp.ne = up V := by
  obtain ⟨x,hx,rfl⟩ := D.point_eta p
  unfold regularColor
  change (if 0 < (-1:ℝ) * _ then _ else _) = _
  rw [ite_eq_left (by linarith)]
  rfl

theorem read_minimum : (D.feature V .minimum).read = ⟨_,_,RibbonWord.cupNeg V⟩ := by
  dsimp only [feature,LocalFeature.read]
  have h := deriv_coreX_neg D.levels.radius_pos D.levels.peak_mem
  have ht : 0 < ((D.tangle V).val.surface.tangent (D.low V)).1 := by
    rw [low,tangent,deriv_coreX_reflect]
    exact neg_pos.mpr h
  have he : (D.tangle V).val.surface.direction (D.low V).1 = -1 := rfl
  erw [ite_eq_right (by rw [he]; linarith)]
  rfl

theorem read_maximum : (D.feature V .maximum).read = ⟨_,_,RibbonWord.cap V⟩ := by
  dsimp only [feature,LocalFeature.read]
  have ht : ((D.tangle V).val.surface.tangent (D.high V)).1 < 0 := by
    rw [high,tangent]
    exact deriv_coreX_neg D.levels.radius_pos D.levels.peak_mem
  have he : (D.tangle V).val.surface.direction (D.high V).1 = -1 := rfl
  erw [ite_eq_left (by rw [he]; linarith)]
  rfl

theorem read_crossing : (D.feature V .crossing).read = ⟨_,_,RibbonWord.xCross s V V⟩ := by
  dsimp only [feature,LocalFeature.read]
  obtain ⟨he,hz⟩ := D.early_velocity V
  obtain ⟨hl,hw⟩ := D.late_velocity V
  have h := (div_neg_of_neg_of_pos he hz).trans (div_pos hl hw)
  cases s
  · dsimp only [over,under]
    erw [D.color_of_positive V _ hz,D.color_of_positive V _ hw,ite_eq_left h]
    rfl
  · dsimp only [over,under]
    erw [D.color_of_positive V _ hz,D.color_of_positive V _ hw,ite_eq_right h.not_gt]
    rfl

/-- The sole ordinary point at each singular height. -/
def ordinary : FeatureKind → (D.tangle V).val.surface.CorePoint
  | .minimum => D.point V D.levels.ordinary D.levels.ordinary_dom
  | .crossing => D.point V (1/2) (by constructor <;> norm_num)
  | .maximum => D.point V (1-D.levels.ordinary) (reflect_dom D.levels.ordinary_dom)

theorem ordinary_height (k : FeatureKind) :
    ((D.tangle V).val.surface.location (D.ordinary V k)).2 = D.eventZ k := by
  cases k <;> rw [ordinary,location]
  exacts [D.levels.ordinary_height,coreZ_half _, (D.levels.peak_fiber (reflect_dom D.levels.ordinary_dom)).mpr (.inl rfl)]

theorem singular_fiber (k : FeatureKind) (p : (D.tangle V).val.surface.CorePoint)
    (h : ((D.tangle V).val.surface.location p).2 = D.eventZ k) :
    p = D.ordinary V k ∨ ((D.tangle V).val.surface.location p).1 = D.eventX k := by
  obtain ⟨x,hx,rfl⟩ := D.point_eta p
  rw [location] at h ⊢
  cases k with
  | minimum =>
    rcases (D.levels.valley_fiber hx).mp h with e|rfl
    · exact .inl (D.point_inj.mpr e)
    · exact .inr (coreX_reflect ..)
  | maximum =>
    rcases (D.levels.peak_fiber hx).mp h with e|rfl
    · exact .inl (D.point_inj.mpr e)
    · exact .inr rfl
  | crossing =>
    rcases (D.levels.crossing_fiber hx).mp h with rfl|e|rfl
    · exact .inr rfl
    · exact .inl (D.point_inj.mpr e)
    · exact .inr (coreX_reflect ..)

theorem ordinary_bottom_velocity : 0 < ((D.tangle V).val.surface.tangent (D.ordinary V .minimum)).2 := by
  rw [ordinary,tangent]
  exact D.levels.bottom_pos _ ⟨D.levels.ordinary_dom.1,D.levels.ordinary_mem.2.trans D.levels.cross_mem.2⟩

theorem ordinary_top_velocity : 0 < ((D.tangle V).val.surface.tangent (D.ordinary V .maximum)).2 := by
  rw [ordinary,tangent]
  exact D.levels.top_pos _ ⟨by linarith [D.levels.ordinary_mem.2,D.levels.cross_mem.2],
    (reflect_dom D.levels.ordinary_dom).2⟩

theorem ordinary_middle_velocity : ((D.tangle V).val.surface.tangent (D.ordinary V .crossing)).2 < 0 := by
  rw [ordinary,tangent]
  exact D.levels.middle_neg _ ⟨D.levels.peak_mem.2,by linarith [D.levels.peak_mem.2]⟩

theorem ordinary_regular (k : FeatureKind) : ((D.tangle V).val.surface.tangent (D.ordinary V k)).2 ≠ 0 := by
  cases k
  exacts [(D.ordinary_bottom_velocity V).ne',(D.ordinary_middle_velocity V).ne,(D.ordinary_top_velocity V).ne']

end Drawing

end

end Turaev94.RibbonGraphs.Curl
