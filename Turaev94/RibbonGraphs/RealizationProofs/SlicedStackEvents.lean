/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackProjection

/-!
# Events and genericity in a stacked projection
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s t a b : List (SignedColor C)} {G : ColoredRibbonSurface C r s} {H : ColoredRibbonSurface C s t}
    {K : ColoredRibbonSurface C a b} {D : StandardProjection G} {E : StandardProjection H}
    {plane : Base} {o m : ℝ} (M : StackHalf D K plane o m)

namespace StackHalf

def event : Event G → Event K
  | .crossing p q => .crossing (M.point p) (M.point q)
  | .minimum p => .minimum (M.point p)
  | .maximum p => .maximum (M.point p)
  | .coupon i => .coupon (M.coupon i)

variable {P : StandardProjection K}
    (frames : ∀ i, P.frame (M.coupon i) = (D.frame i).compress o)

include frames

theorem levels (e : Event G) :
    (M.event e).lower P = o + e.lower D/2 ∧ (M.event e).upper P = o + e.upper D/2 := by
  cases e with
  | coupon i => simp only [event,Event.lower,Event.upper,frames,CouponFrame.compress,and_self]
  | crossing p _ | minimum p | maximum p => exact ⟨(M.compare p).level,(M.compare p).level⟩

theorem widths (e : Event G) (h : e.Occurs) :
    (M.event e).left P = e.left D ∧ (M.event e).right P = e.right D := by
  cases e with
  | coupon i => simp only [event,Event.left,Event.right,frames,CouponFrame.compress,and_self]
  | crossing p q => exact ⟨M.width p (M.crossing_far h).1,M.width p (M.crossing_far h).1⟩
  | minimum p => exact ⟨M.width p (M.away (.minimum p) h _ ⟨le_rfl,le_rfl⟩),M.width p (M.away (.minimum p) h _ ⟨le_rfl,le_rfl⟩)⟩
  | maximum p => exact ⟨M.width p (M.away (.maximum p) h _ ⟨le_rfl,le_rfl⟩),M.width p (M.away (.maximum p) h _ ⟨le_rfl,le_rfl⟩)⟩

end StackHalf

namespace CoreCompression

variable {p : G.surface.CorePoint} {q : K.surface.CorePoint}
    (c : CoreCompression G K plane o m p q) (hd : D.IsGeneric)

include c hd

theorem critical_extremum (h : (K.surface.tangent q).2 = 0) :
    (Event.minimum q).Occurs ∨ (Event.maximum q).Occurs :=
  (hd.critical_extremum p (c.critical_iff.mp h)).imp (c.minimum_of_minimum hd) (c.maximum_of_maximum hd)

theorem min_nondegenerate (h : (Event.minimum q).Occurs) :
    0 < deriv (deriv (K.surface.heightFunction q.1)) q.2.val := by
  have old := (c.minimum_iff hd).mp h
  rw [c.second_height ((G.surface.heightFunction_deriv_eq_tangent_snd p).symm.trans old.2.deriv_eq_zero)]
  exact div_pos (mul_pos (hd.min_nondegenerate p old) (sq_pos_of_ne_zero c.speed_ne_zero)) (by norm_num)

theorem max_nondegenerate (h : (Event.maximum q).Occurs) :
    deriv (deriv (K.surface.heightFunction q.1)) q.2.val < 0 := by
  have old := (c.maximum_iff hd).mp h
  rw [c.second_height ((G.surface.heightFunction_deriv_eq_tangent_snd p).symm.trans old.2.deriv_eq_zero)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hd.max_nondegenerate p old)
    (sq_pos_of_ne_zero c.speed_ne_zero)) (by norm_num)

end CoreCompression

variable {J : ColoredRibbonSurface C r t} (S : StackedRepresentative G H J)
    (L : StackHalf D J .top 0 m) (U : StackHalf E J .bottom (1/2) m)
    (lo : ∀ i, L.coupon i = S.coupons (.inl i)) (hi : ∀ i, U.coupon i = S.coupons (.inr i))
    (cores : ∀ q, (∃ p, Nonempty (CoreCompression G J .top 0 m p q)) ∨
      ∃ p, Nonempty (CoreCompression H J .bottom (1/2) m p q))
    (hd : D.IsGeneric) (he : E.IsGeneric)

include cores hd he lo hi in
theorem stack_event_cases (e : Event J) (h : e.Occurs) :
    (∃ a, a.Occurs ∧ L.event a = e) ∨ ∃ b, b.Occurs ∧ U.event b = e := by
  cases e with
  | coupon i =>
    obtain ⟨j|j,rfl⟩ := S.coupons.surjective i
    · exact .inl ⟨.coupon j,trivial,congrArg Event.coupon (lo j)⟩
    · exact .inr ⟨.coupon j,trivial,congrArg Event.coupon (hi j)⟩
  | crossing p q =>
    obtain ⟨v,⟨c⟩⟩|⟨v,⟨c⟩⟩ := cores p
    · obtain ⟨x,y,rfl,rfl,h'⟩ := L.crossing_preimage c h
      exact .inl ⟨.crossing x y,h',rfl⟩
    · obtain ⟨x,y,rfl,rfl,h'⟩ := U.crossing_preimage c h
      exact .inr ⟨.crossing x y,h',rfl⟩
  | minimum p =>
    obtain ⟨v,⟨c⟩⟩|⟨v,⟨c⟩⟩ := cores p
    · have hv := (c.minimum_iff hd).mp h
      exact .inl ⟨.minimum v,hv,congrArg Event.minimum (L.point_eq c (L.away (.minimum v) hv _ ⟨le_rfl,le_rfl⟩))⟩
    · have hv := (c.minimum_iff he).mp h
      exact .inr ⟨.minimum v,hv,congrArg Event.minimum (U.point_eq c (U.away (.minimum v) hv _ ⟨le_rfl,le_rfl⟩))⟩
  | maximum p =>
    obtain ⟨v,⟨c⟩⟩|⟨v,⟨c⟩⟩ := cores p
    · have hv := (c.maximum_iff hd).mp h
      exact .inl ⟨.maximum v,hv,congrArg Event.maximum (L.point_eq c (L.away (.maximum v) hv _ ⟨le_rfl,le_rfl⟩))⟩
    · have hv := (c.maximum_iff he).mp h
      exact .inr ⟨.maximum v,hv,congrArg Event.maximum (U.point_eq c (U.away (.maximum v) hv _ ⟨le_rfl,le_rfl⟩))⟩

include cores hd he in
theorem stack_generic {P : StandardProjection J}
    (lf : ∀ i, P.frame (L.coupon i) = (D.frame i).compress 0)
    (uf : ∀ i, P.frame (U.coupon i) = (E.frame i).compress (1/2))
    (ev : ∀ e : Event J, e.Occurs → (∃ a, a.Occurs ∧ L.event a = e) ∨ ∃ b, b.Occurs ∧ U.event b = e) :
    P.IsGeneric := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply ((hd.finite.image L.event).union (he.finite.image U.event)).subset
    intro e h
    exact ev e h
  · intro x y hx hy hn
    obtain ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ := ev x hx <;> obtain ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩ := ev y hy
    · simpa only [(L.levels lf _).1,(L.levels lf _).2,add_lt_add_iff_left,div_lt_div_iff_of_pos_right
        (by norm_num : (0:ℝ)<2)] using hd.isolated a b ha hb (fun h ↦ hn (congrArg L.event h))
    · left
      rw [(L.levels lf _).2,(U.levels uf _).1]
      linarith [(a.heights_interior D ha).2.2,(b.heights_interior E hb).1.1]
    · right
      rw [(L.levels lf _).2,(U.levels uf _).1]
      linarith [(b.heights_interior D hb).2.2,(a.heights_interior E ha).1.1]
    · simpa only [(U.levels uf _).1,(U.levels uf _).2,add_lt_add_iff_left,div_lt_div_iff_of_pos_right
        (by norm_num : (0:ℝ)<2)] using he.isolated a b ha hb (fun h ↦ hn (congrArg U.event h))
  · intro p h
    obtain ⟨x,⟨c⟩⟩|⟨x,⟨c⟩⟩ := cores p
    · exact c.critical_extremum hd h
    · exact c.critical_extremum he h
  · intro p h
    obtain ⟨x,⟨c⟩⟩|⟨x,⟨c⟩⟩ := cores p
    · exact c.min_nondegenerate hd h
    · exact c.min_nondegenerate he h
  · intro p h
    obtain ⟨x,⟨c⟩⟩|⟨x,⟨c⟩⟩ := cores p
    · exact c.max_nondegenerate hd h
    · exact c.max_nondegenerate he h

end

end Turaev94.RibbonGraphs
