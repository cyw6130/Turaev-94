/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStackHalves

/-!
# Standard projection of a collar-smoothed stack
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

include M

theorem width (p : G.surface.CorePoint) (far : m < plane.atDistance (G.surface.location p).2) :
    (K.surface.location (M.point p)).1 = (G.surface.location p).1 := by
  have hx := congrArg (fun x : Space ↦ x.1) ((M.compare p).point_eq far)
  exact hx

theorem depth (p : G.surface.CorePoint) (far : m < plane.atDistance (G.surface.location p).2) :
    K.surface.depthCoord (M.point p) = G.surface.depthCoord p := by
  have hy := congrArg (fun x : Space ↦ x.2.1) ((M.compare p).point_eq far)
  exact hy

theorem point_eq {p : G.surface.CorePoint} {q : K.surface.CorePoint}
    (c : CoreCompression G K plane o m p q) (far : m < plane.atDistance (G.surface.location p).2) :
    M.point p = q := K.surface.coreCurve_injective (((M.compare p).point_eq far).trans (c.point_eq far).symm)

theorem crossing_far {p q : G.surface.CorePoint} (h : G.surface.Overcrossing p q) :
    m < plane.atDistance (G.surface.location p).2 ∧ m < plane.atDistance (G.surface.location q).2 := by
  have hp := M.away (.crossing p q) h _ ⟨le_rfl,le_rfl⟩
  exact ⟨hp, h.1 ▸ hp⟩

theorem overcrossing {p q : G.surface.CorePoint} (h : G.surface.Overcrossing p q) :
    K.surface.Overcrossing (M.point p) (M.point q) := by
  obtain ⟨f,g⟩ := M.crossing_far h
  exact ⟨Prod.ext ((M.width p f).trans ((congrArg Prod.fst h.1).trans (M.width q g).symm))
    (by rw [(M.compare p).level,(M.compare q).level,h.1]),by rw [M.depth p f,M.depth q g]; exact h.2⟩

theorem crossing_preimage {p : G.surface.CorePoint} {x y : K.surface.CorePoint}
    (c : CoreCompression G K plane o m p x) (h : K.surface.Overcrossing x y) :
    ∃ v w, M.point v = x ∧ M.point w = y ∧ G.surface.Overcrossing v w := by
  have lev := c.level
  have same := congrArg Prod.snd h.1
  have mem := G.surface.core_level_mem p
  have far : m < plane.atDistance (G.surface.location p).2 := by
    by_contra! hn
    have f := M.flat _ mem hn
    exact h.2.ne ((f x lev).trans (f y (same.symm.trans lev)).symm)
  obtain ⟨q,rfl⟩ := M.fiber _ mem far y (same.symm.trans lev)
  obtain rfl := M.point_eq c far
  have eq : (G.surface.location p).2 = (G.surface.location q).2 := by linarith [(M.compare q).level]
  have far' := eq ▸ far
  exact ⟨p,q,rfl,rfl,Prod.ext ((M.width p far).symm.trans ((congrArg Prod.fst h.1).trans (M.width q far'))) eq,
    by simpa only [M.depth p far,M.depth q far'] using h.2⟩

theorem double_points {p q : G.surface.CorePoint} (h : G.surface.Overcrossing p q) (x : K.surface.CorePoint)
    (hx : K.surface.location x = K.surface.location (M.point p)) : x = M.point p ∨ x = M.point q := by
  have far := (M.crossing_far h).1
  obtain ⟨w,rfl⟩ := M.fiber _ (G.surface.core_level_mem p) far x ((congrArg Prod.snd hx).trans (M.compare p).level)
  have z : (G.surface.location w).2 = (G.surface.location p).2 := by
    linarith [(M.compare w).level,(M.compare p).level,congrArg Prod.snd hx]
  have wx := ((M.width w (z ▸ far)).symm.trans ((congrArg Prod.fst hx).trans (M.width p far)))
  exact (D.double_points p q w h (Prod.ext wx z)).imp (congrArg M.point) (congrArg M.point)

theorem transverse {p q : G.surface.CorePoint} (h : G.surface.Overcrossing p q) :
    pictureArea (K.surface.tangent (M.point p)) (K.surface.tangent (M.point q)) ≠ 0 := by
  obtain ⟨a,b⟩ := M.crossing_far h
  have eq : pictureArea (K.surface.tangent (M.point p)) (K.surface.tangent (M.point q)) =
      pictureArea (G.surface.tangent p) (G.surface.tangent q) *
        deriv (M.compare p).parameter (M.point p).2.val * deriv (M.compare q).parameter (M.point q).2.val / 2 := by
    simp only [pictureArea,(M.compare p).tangent_width a,(M.compare q).tangent_width b,
      (M.compare p).tangent_height,(M.compare q).tangent_height]
    ring
  rw [eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (D.transverse p q h) (M.compare p).speed_ne_zero)
    (M.compare q).speed_ne_zero) (by norm_num)

theorem coupon_contacts (q : K.surface.CorePoint) (i : Fin G.surface.coupons) :
    K.surface.location q ∈ ((D.frame i).compress o).rectangle ↔ K.surface.AttachedAt q (M.coupon i) := by
  have flat := (M.coupon_data i).frame (D.flat i)
  rw [← K.surface.coreCurve_mem_coupon_iff,flat.1]
  refine ⟨fun h ↦ ⟨h,?_⟩,And.left⟩
  let z := 2*((K.surface.location q).2-o)
  have rect := ((D.frame i).mem_compress_rectangle ..).mp h
  have ext : z ∈ Icc ((Event.coupon i).lower D) ((Event.coupon i).upper D) := rect.2
  have far := M.away (.coupon i) trivial z ext
  have ints := (Event.coupon i).heights_interior D trivial
  obtain ⟨p,rfl⟩ := M.fiber z ⟨ints.1.1.le.trans ext.1,ext.2.trans ints.2.2.le⟩ far q (by dsimp [z]; ring)
  have lev : (G.surface.location p).2 = z := by dsimp [z]; rw [(M.compare p).level]; ring
  have fp := lev ▸ far
  have inc : G.surface.location p ∈ (D.frame i).rectangle := ⟨M.width p fp ▸ rect.1,lev ▸ ext⟩
  have att := (G.surface.coreCurve_mem_coupon_iff p i).mpr ((D.coupon_contacts p i).mp inc)
  rw [(D.flat i).1] at att
  exact (M.depth p fp).trans att.2

end StackHalf

variable {J : ColoredRibbonSurface C r t} {m : ℝ} (S : StackedRepresentative G H J)
    (L : StackHalf D J .top 0 m) (U : StackHalf E J .bottom (1/2) m)

theorem exists_stack_projection
    (lo : ∀ i, L.coupon i = S.coupons (.inl i)) (hi : ∀ i, U.coupon i = S.coupons (.inr i))
    (cover : ∀ q, (∃ p, Nonempty (CoreCompression G J .top 0 m p q)) ∨
      ∃ p, Nonempty (CoreCompression H J .bottom (1/2) m p q)) :
    ∃ P : StandardProjection J, (∀ i, P.frame (L.coupon i) = (D.frame i).compress 0) ∧
      ∀ i, P.frame (U.coupon i) = (E.frame i).compress (1/2) := by
  obtain ⟨F,flat,disj,l,u⟩ := S.exists_frames D E
  obtain ⟨bb,ba,bc⟩ := S.isBlackboard D E
  have cross {p q} (h : J.surface.Overcrossing p q) :
      (∃ v w, L.point v = p ∧ L.point w = q ∧ G.surface.Overcrossing v w) ∨
      (∃ v w, U.point v = p ∧ U.point w = q ∧ H.surface.Overcrossing v w) := by
    obtain ⟨v,⟨c⟩⟩|⟨v,⟨c⟩⟩ := cover p
    · exact .inl (L.crossing_preimage c h)
    · exact .inr (U.crossing_preimage c h)
  refine ⟨{
    frame := F
    flat := flat
    disjoint_frames := disj
    band_blackboard := bb
    annulus_blackboard := ba
    coupon_blackboard := bc
    regular := S.tangent_ne_zero D E
    separated_depth := by
      intro p q ne eq hd
      have hx := congrArg Prod.fst eq
      have hz := congrArg Prod.snd eq
      exact ne (J.surface.coreCurve_injective (Prod.ext hx (Prod.ext hd hz)))
    double_points := by
      intro p q x h hx
      rcases cross h with ⟨v,w,rfl,rfl,h'⟩|⟨v,w,rfl,rfl,h'⟩
      · exact L.double_points h' x hx
      · exact U.double_points h' x hx
    transverse := by
      intro p q h
      rcases cross h with ⟨v,w,rfl,rfl,h'⟩|⟨v,w,rfl,rfl,h'⟩
      · exact L.transverse h'
      · exact U.transverse h'
    interior_crossings := by
      intro p q h
      rcases cross h with ⟨v,w,rfl,rfl,h'⟩|⟨v,w,rfl,rfl,h'⟩
      · obtain ⟨v',w'⟩ := D.interior_crossings _ _ h'
        exact ⟨(L.compare v).interior v',(L.compare w).interior w'⟩
      · obtain ⟨v',w'⟩ := E.interior_crossings _ _ h'
        exact ⟨(U.compare v).interior v',(U.compare w).interior w'⟩
    coupon_contacts := by
      intro p q
      obtain ⟨i|i,rfl⟩ := S.coupons.surjective q
      · rw [l,← lo]; exact L.coupon_contacts p i
      · rw [u,← hi]; exact U.coupon_contacts p i },fun i ↦ (lo i) ▸ l i,fun i ↦ (hi i) ▸ u i⟩

end

end Turaev94.RibbonGraphs
