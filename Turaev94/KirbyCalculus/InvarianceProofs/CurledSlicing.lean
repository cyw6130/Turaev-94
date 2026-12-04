/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnularDrawing
public import Turaev94.KirbyCalculus.InvarianceProofs.CurledCircle
public import Turaev94.KirbyCalculus.InvarianceProofs.CurledCircleValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The three slices of the unit-framed curled unknot

The height is a sine wave. Its lowest and highest fibers each contain one
point and its middle fiber consists of the two points of the crossing.
Consequently all left and right cut contexts at these features are empty.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus.KirbySign

open CategoryTheory RibbonGraphs StandardProjection Real Set Filter Topology

noncomputable section

private abbrev AngleParam := Ico (0 : ℝ) (2 * π)
private def zeroAngle : AngleParam := ⟨0,le_rfl,two_pi_pos⟩
private def halfTurn : AngleParam := ⟨π,pi_pos.le,by linarith [pi_pos]⟩
private def topAngle : AngleParam := ⟨π/2,by linarith [pi_pos],by linarith [pi_pos]⟩
private def bottomAngle : AngleParam := ⟨π + π/2,by linarith [pi_pos],by linarith [pi_pos]⟩

private theorem angle_eq {t u : AngleParam} (hc : cos t = cos u) (hs : sin t = sin u) : t = u := by
  have h : ((0 : Fin 1), t) = (0,u) := FramedLinkDiagram.round_injective
    (Complex.ext (by simp [circleMap_zero_re,hc]) (by simp [circleMap_zero_im,hs]))
  exact congrArg Prod.snd h

private theorem sin_eq_bot {t : AngleParam} (h : sin t = -1) : t = bottomAngle := by
  apply angle_eq
  · have hh := sin_sq_add_cos_sq (t : ℝ)
    simp [bottomAngle,cos_add]
    nlinarith
  · simpa [bottomAngle,sin_add] using h

private theorem sin_eq_top {t : AngleParam} (h : sin t = 1) : t = topAngle := by
  apply angle_eq
  · have hh := sin_sq_add_cos_sq (t : ℝ)
    simp [topAngle]
    nlinarith
  · simpa [topAngle] using h

private theorem sin_eq_middle {t : AngleParam} (h : sin t = 0) : t = zeroAngle ∨ t = halfTurn := by
  rcases sin_eq_zero_iff_cos_eq.mp h with hc | hc
  · exact Or.inl (angle_eq (by simpa [zeroAngle] using hc) (by simpa [zeroAngle] using h))
  · exact Or.inr (angle_eq (by simpa [halfTurn] using hc) (by simpa [halfTurn] using h))

private theorem second_zero {f : ℝ → ℝ} {x : ℝ} (lo : IsLocalMin f x) (hi : IsLocalMax f x) :
    deriv (deriv f) x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ ↦ f x := by
    filter_upwards [lo,hi] with y hy hz using le_antisymm hz hy
  simpa [deriv_const'] using he.deriv.deriv_eq

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    {A : Annulus} (hbb : A.IsBlackboard) (hs : ∀ p ∈ A.support, p.2.2 ∈ Ioo (0 : ℝ) 1)
    (X : C) (s : KirbySign) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (core : ∀ t, A.param (t,1/2) = (s.curledUnknot c r hr).curve 0 (2 * π * t))

private abbrev singlePoint := annulusPoint (G := A.singleGraph hbb hs X) (0 : Fin 1)

include core

private theorem loc (t : AngleParam) :
    (A.singleGraph hbb hs X).surface.location (singlePoint hbb hs X t) = (c.re + r * (cos t * sin (sin t)),c.im + r * sin t) :=
  congrArg picture (coreCurve_annulusPoint (G := (A.singleGraph hbb hs X)) _ (s.curledUnknot c r hr) 0 core t)

private theorem tan (t : AngleParam) : (A.singleGraph hbb hs X).surface.tangent (singlePoint hbb hs X t) =
    (2 * π * (r * (-sin t * sin (sin t) + cos t * (cos (sin t) * cos t))),
     2 * π * (r * cos t)) := by
  rw [tangent_annulusPoint (G := (A.singleGraph hbb hs X)) (0 : Fin 1) (s.curledUnknot c r hr) 0 core t]
  simp only [curledUnknot, curlProjection, deriv_curlPlane]

private theorem height (t : ℝ) :
    (A.singleGraph hbb hs X).surface.heightFunction (.inr (0 : Fin 1)) t = c.im + r * sin (2 * π * t) :=
  congrArg (fun p : Space ↦ p.2.2) (core t)

private theorem hderiv (t : ℝ) :
    deriv ((A.singleGraph hbb hs X).surface.heightFunction (.inr (0 : Fin 1))) t = r * (cos (2*π*t) * (2*π)) := by
  rw [funext (height hbb hs X s c r hr core)]
  simpa only [id_eq, mul_one, Function.comp_apply] using ((((hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (2*π))).const_mul r).const_add c.im).deriv

private theorem hsecond (t : AngleParam) :
    deriv (deriv ((A.singleGraph hbb hs X).surface.heightFunction (singlePoint hbb hs X t).1)) (singlePoint hbb hs X t).2.val =
      r * ((-sin t * (2*π)) * (2*π)) := by
  rw [show deriv ((A.singleGraph hbb hs X).surface.heightFunction (singlePoint hbb hs X t).1) = _ from funext (hderiv hbb hs X s c r hr core)]
  let z := (singlePoint hbb hs X t).2.val
  have h := ((((hasDerivAt_cos _).comp z ((hasDerivAt_id z).const_mul (2*π))).mul_const
    (2*π)).const_mul r).deriv
  have ht : 2 * π * z = t := by change 2 * π * (_ / (2*π)) = _; field_simp
  simpa only [id_eq, mul_one, ht, Function.comp_apply] using h

private theorem height_pt (t : AngleParam) :
    (A.singleGraph hbb hs X).surface.heightFunction (singlePoint hbb hs X t).1 (singlePoint hbb hs X t).2.val = c.im + r * sin t :=
  congrArg Prod.snd (loc hbb hs X s c r hr core t)

private theorem critical {t : AngleParam} (h : ((A.singleGraph hbb hs X).surface.tangent (singlePoint hbb hs X t)).2 = 0) :
    t = bottomAngle ∨ t = topAngle := by
  rw [tan hbb hs X s c r hr core] at h
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_pi_pos.ne')).resolve_left hr.ne'
  exact (cos_eq_zero_iff_sin_eq.mp hc).elim (Or.inr ∘ sin_eq_top) (Or.inl ∘ sin_eq_bot)

private theorem minOccurs : (Event.minimum (singlePoint hbb hs X bottomAngle)).Occurs := by
  refine ⟨trivial, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [height_pt hbb hs X s c r hr core]
  change _ ≤ (A.singleGraph hbb hs X).surface.heightFunction (.inr (0 : Fin 1)) y
  rw [height hbb hs X s c r hr core]
  simp only [bottomAngle,sin_add,sin_pi,cos_pi,sin_pi_div_two,cos_pi_div_two,zero_mul,
    zero_add,mul_neg,mul_one]
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin (2*π*y)) hr.le]

private theorem maxOccurs : (Event.maximum (singlePoint hbb hs X topAngle)).Occurs := by
  refine ⟨trivial, Filter.Eventually.of_forall fun y ↦ ?_⟩
  rw [height_pt hbb hs X s c r hr core]
  change (A.singleGraph hbb hs X).surface.heightFunction (.inr (0 : Fin 1)) y ≤ _
  rw [height hbb hs X s c r hr core]
  simp only [topAngle,sin_pi_div_two,mul_one]
  linarith [mul_le_mul_of_nonneg_left (sin_le_one (2*π*y)) hr.le]

private theorem minSecond :
    0 < deriv (deriv ((A.singleGraph hbb hs X).surface.heightFunction (singlePoint hbb hs X bottomAngle).1)) (singlePoint hbb hs X bottomAngle).2.val := by
  rw [hsecond hbb hs X s c r hr core]
  simp [bottomAngle,sin_add]
  positivity

private theorem maxSecond :
    deriv (deriv ((A.singleGraph hbb hs X).surface.heightFunction (singlePoint hbb hs X topAngle).1)) (singlePoint hbb hs X topAngle).2.val < 0 := by
  rw [hsecond hbb hs X s c r hr core]
  simp [topAngle]
  positivity

private theorem eq_of_minOccurs {t : AngleParam} (h : (Event.minimum (singlePoint hbb hs X t)).Occurs) :
    t = bottomAngle := by
  have hd := h.2.deriv_eq_zero
  change deriv ((A.singleGraph hbb hs X).surface.heightFunction (.inr (0 : Fin 1))) (singlePoint hbb hs X t).2.val = 0 at hd
  have hx : ((A.singleGraph hbb hs X).surface.tangent (singlePoint hbb hs X t)).2 = 0 := by
    rw [tan hbb hs X s c r hr core]
    rw [hderiv hbb hs X s c r hr core] at hd
    have he : 2 * π * (singlePoint hbb hs X t).2.val = t := by change 2 * π * (_ / (2*π)) = _; field_simp
    rw [he] at hd
    dsimp
    linarith only [hd, show 2*π*(r*cos (t : ℝ)) = r*(cos t*(2*π)) by ring]
  rcases critical hbb hs X s c r hr core hx with h' | rfl
  · exact h'
  · exact ((maxSecond hbb hs X s c r hr core).ne (second_zero h.2 (maxOccurs hbb hs X s c r hr core).2)).elim

private theorem eq_of_maxOccurs {t : AngleParam} (h : (Event.maximum (singlePoint hbb hs X t)).Occurs) :
    t = topAngle := by
  have hd := h.2.deriv_eq_zero
  change deriv ((A.singleGraph hbb hs X).surface.heightFunction (.inr (0 : Fin 1))) (singlePoint hbb hs X t).2.val = 0 at hd
  rw [hderiv hbb hs X s c r hr core] at hd
  have he : 2 * π * (singlePoint hbb hs X t).2.val = t := by change 2 * π * (_ / (2*π)) = _; field_simp
  rw [he] at hd
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hr.ne')).resolve_right two_pi_pos.ne'
  rcases cos_eq_zero_iff_sin_eq.mp hc with h' | h'
  · exact sin_eq_top h'
  · obtain rfl := sin_eq_bot h'
    exact ((minSecond hbb hs X s c r hr core).ne' (second_zero (minOccurs hbb hs X s c r hr core).2 h.2)).elim

private def overAngle : KirbySign → AngleParam
  | .positive => halfTurn
  | .negative => zeroAngle

private def underAngle : KirbySign → AngleParam
  | .positive => zeroAngle
  | .negative => halfTurn

private theorem over_iff (t u : AngleParam) :
    (A.singleGraph hbb hs X).surface.Overcrossing (singlePoint hbb hs X t) (singlePoint hbb hs X u) ↔ t = overAngle s ∧ u = underAngle s := by
  rw [overcrossing_annulusPoint_iff (G := (A.singleGraph hbb hs X)) (0 : Fin 1) (s.curledUnknot c r hr) 0 core t u,
    mem_crossings_curledUnknot_iff]
  cases s <;> simp [overAngle,underAngle,halfTurn,zeroAngle,Subtype.ext_iff]

omit core in
private def isolatedSlice {G : ColoredRibbonSurface C [] []} (D : StandardProjection G)
    (e : LocalFeature G)
    (h : ∀ p, (G.surface.location p).2 = (e.event.lower D + e.event.upper D) / 2 →
      (G.surface.location p).1 = e.event.left D ∧ (G.surface.location p).1 = e.event.right D) :
    HorizontalSlice D where
  feature := e
  leftContext := {
    points := []
    complete := by
      intro p
      simp only [List.not_mem_nil, false_iff, not_and]
      exact fun hz ↦ (h p hz).1.not_lt
    ordered := .nil
    regular := fun _ h ↦ (List.not_mem_nil h).elim }
  rightContext := {
    points := []
    complete := by
      intro p
      simp only [List.not_mem_nil, false_iff, not_and]
      exact fun hz ↦ (h p hz).2.not_gt
    ordered := .nil
    regular := fun _ h ↦ (List.not_mem_nil h).elim }

omit core

private abbrev WordData (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] :=
  (a : List (SignedColor C)) × (b : List (SignedColor C)) × RibbonWord a b

private def packed {a b : List (SignedColor C)} (w : RibbonWord a b) : WordData C := ⟨a,b,w⟩

private def padding (l r : List (SignedColor C)) (w : WordData C) : WordData C :=
  packed (((RibbonWord.id l).tensor w.2.2).tensor (.id r))

private theorem isolated_word {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    (s : HorizontalSlice D) {a b : List (SignedColor C)} {w : RibbonWord a b}
    (hl : s.leftContext.colors = []) (hr : s.rightContext.colors = [])
    (hf : s.feature.read = packed w) :
    packed s.word = packed (((RibbonWord.id []).tensor w).tensor (.id [])) := by
  change padding s.leftContext.colors s.rightContext.colors s.feature.read = padding [] [] (packed w)
  rw [hl,hr,hf]

private theorem prepend_slice {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    (s : HorizontalSlice D) {a b c : List (SignedColor C)} (v : RibbonWord a b)
    (h : packed s.word = packed v) (t : Slices D b c) :
    ∃ w : Slices D a c, w.events = s.feature.event :: t.events ∧
      w.readWord = v.comp t.readWord := by
  obtain ⟨rfl,rest⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl,e⟩ := Sigma.mk.inj_iff.mp (eq_of_heq rest)
  obtain rfl := eq_of_heq e
  exact ⟨.step s t,rfl,rfl⟩

private theorem three_slices {G : ColoredRibbonSurface C [] []} {D : StandardProjection G}
    (a b c : HorizontalSlice D) {u v : List (SignedColor C)}
    {x : RibbonWord [] u} {y : RibbonWord u v} {z : RibbonWord v []}
    (ha : packed a.word = packed x) (hb : packed b.word = packed y) (hc : packed c.word = packed z) :
    ∃ w : Slices D [] [], w.events = [a.feature.event,b.feature.event,c.feature.event] ∧
      w.readWord = x.comp (y.comp (z.comp (.id []))) := by
  obtain ⟨p,hp,wp⟩ := prepend_slice c z hc (.vertical [])
  obtain ⟨q,hq,wq⟩ := prepend_slice b y hb p
  obtain ⟨t,ht,wt⟩ := prepend_slice a x ha q
  exact ⟨t,by rw [ht,hq,hp]; rfl,by rw [wt,wq,wp]; rfl⟩

include core

/-- The drawn curl admits a complete slicing at its minimum, crossing and maximum. -/
theorem exists_slicing_curledUnknot (ha : A.increasing = true) :
    ∃ d : StandardProjection.SlicedProjection ((s.curledUnknot c r hr).singleAnnulusProjection
      (X := X) (hbb := hbb) (hs := hs) core), WordEquiv true d.readWord (s.curledCircleWord X) := by
  let G := A.singleGraph hbb hs X
  let drawing := (s.curledUnknot c r hr).singleAnnulusProjection (X := X) (hbb := hbb) (hs := hs) core
  let p : AngleParam → G.surface.CorePoint := singlePoint hbb hs X
  have surj : Function.Surjective p := FramedLinkDiagram.bijective_annulusPoint_singleGraph.2
  have hloc := loc hbb hs X s c r hr core
  have htan := tan hbb hs X s c r hr core
  let over := overAngle s
  let under := underAngle s
  have ho := (over_iff hbb hs X s c r hr core over under).2 ⟨rfl,rfl⟩
  have reg (t : AngleParam) (ht : t = zeroAngle ∨ t = halfTurn) : (G.surface.tangent (p t)).2 ≠ 0 := by
    rw [show G.surface.tangent (p t) = _ from htan t]
    rcases ht with rfl | rfl <;> simp [zeroAngle, halfTurn, hr.ne', pi_ne_zero]
  let first : LocalFeature G := .minimum (p bottomAngle) (minOccurs hbb hs X s c r hr core)
  let mid : LocalFeature G := .crossing (p over) (p under) ho
    (reg over (by cases s <;> simp [over,overAngle])) (reg under (by cases s <;> simp [under,underAngle]))
  let last : LocalFeature G := .maximum (p topAngle) (maxOccurs hbb hs X s c r hr core)
  have posMin : G.surface.location (p bottomAngle) = (c.re,c.im-r) := by
    simpa [bottomAngle,sin_add,cos_add,sub_eq_add_neg] using hloc bottomAngle
  have posMax : G.surface.location (p topAngle) = (c.re,c.im+r) := by
    simpa [topAngle] using hloc topAngle
  have posMid (t : AngleParam) (ht : t = zeroAngle ∨ t = halfTurn) :
      G.surface.location (p t) = (c.re,c.im) := by
    rcases ht with rfl | rfl
    · simpa [zeroAngle] using hloc zeroAngle
    · simpa [halfTurn] using hloc halfTurn
  have hmid := posMid over (by cases s <;> simp [over,overAngle])
  have fiber (q : G.surface.CorePoint) (z : ℝ) (hz : z = c.im-r ∨ z = c.im ∨ z = c.im+r)
      (hq : (G.surface.location q).2 = z) : (G.surface.location q).1 = c.re := by
    obtain ⟨t,rfl⟩ := surj q
    have he : c.im + r*sin t = z := (congrArg Prod.snd (hloc t)).symm.trans hq
    rcases hz with rfl | rfl | rfl
    · have hh : r*sin t = r*(-1) := by linarith
      obtain rfl := sin_eq_bot (mul_left_cancel₀ hr.ne' hh)
      exact congrArg Prod.fst posMin
    · have hh : r*sin t = 0 := by linarith
      exact congrArg Prod.fst (posMid t (sin_eq_middle ((mul_eq_zero.mp hh).resolve_left hr.ne')))
    · have hh : r*sin t = r*1 := by linarith
      obtain rfl := sin_eq_top (mul_left_cancel₀ hr.ne' hh)
      exact congrArg Prod.fst posMax
  let mk (e : LocalFeature G) (q : G.surface.CorePoint)
      (z : ℝ) (hz : z = c.im-r ∨ z = c.im ∨ z = c.im+r)
      (hp : G.surface.location q = (c.re,z))
      (hs : e.event.lower drawing = (G.surface.location q).2 ∧
        e.event.upper drawing = (G.surface.location q).2 ∧
        e.event.left drawing = (G.surface.location q).1 ∧
        e.event.right drawing = (G.surface.location q).1) :=
    isolatedSlice drawing e (fun v hv ↦ by
      rw [hs.1, hs.2.1, hp] at hv
      rw [hs.2.2.1,hs.2.2.2,hp]
      exact ⟨fiber v z hz (by linarith),fiber v z hz (by linarith)⟩)
  let a := mk first _ _ (Or.inl rfl) posMin ⟨rfl,rfl,rfl,rfl⟩
  let b := mk mid _ _ (Or.inr (Or.inl rfl)) hmid ⟨rfl,rfl,rfl,rfl⟩
  let d := mk last _ _ (Or.inr (Or.inr rfl)) posMax ⟨rfl,rfl,rfl,rfl⟩
  have hmin : 0 > G.surface.direction (p bottomAngle).1 * (G.surface.tangent (p bottomAngle)).1 := by
    change 0 > (if A.increasing then (1:ℝ) else -1) * (G.surface.tangent (p bottomAngle)).1
    rw [htan,ha]
    simp [bottomAngle,sin_add,cos_add]
    positivity [sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [pi_gt_three])]
  have hmax : 0 > G.surface.direction (p topAngle).1 * (G.surface.tangent (p topAngle)).1 := by
    change 0 > (if A.increasing then (1:ℝ) else -1) * (G.surface.tangent (p topAngle)).1
    rw [htan,ha]
    simp [topAngle]
    positivity [sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [pi_gt_three])]
  have firstRead : first.read = ⟨[],[SignedColor.up X,.down X],RibbonWord.cupNeg X⟩ :=
    ite_eq_right hmin.asymm
  have lastRead : last.read = ⟨[SignedColor.down X,.up X],[],RibbonWord.capNeg X⟩ :=
    ite_eq_right hmax.asymm
  let k := 2 * π * r
  have hk : 0 < k := mul_pos two_pi_pos hr
  have tz : G.surface.tangent (p zeroAngle) = (k,k) := by simpa [k,zeroAngle] using htan zeroAngle
  have tp : G.surface.tangent (p halfTurn) = (k,-k) := by simpa [k,halfTurn] using htan halfTurn
  have dir (t : AngleParam) : G.surface.direction (p t).1 = 1 := by
    change (if A.increasing then (1 : ℝ) else -1) = 1
    rw [ha]; rfl
  have color (t : AngleParam) : StandardProjection.strandColor G (p t).1 = X := rfl
  have zcolor (h) : regularColor G (p zeroAngle) h = .up X := by
    simp [regularColor,dir,tz,hk,color]
  have pcolor (h) : regularColor G (p halfTurn) h = .down X := by
    simp [regularColor,dir,tp,hk.not_gt,color]
  let slope (t : AngleParam) := (G.surface.tangent (p t)).1 / (G.surface.tangent (p t)).2
  have slope₀ : slope zeroAngle = 1 := by simp [slope,tz,hk.ne']
  have slopeπ : slope halfTurn = -1 := by simp [slope,tp,hk.ne']
  let sign := match s with | .positive => CrossingSign.neg | .negative => .pos
  let cross := RibbonWord.crossing sign (SignedColor.up X) (.down X)
  have midRead : mid.read = packed cross := by
    cases s with
    | positive =>
      have h : ¬ slope zeroAngle < slope halfTurn := by rw [slope₀,slopeπ]; norm_num
      let u := regularColor G (p zeroAngle) (reg _ (Or.inl rfl))
      let v := regularColor G (p halfTurn) (reg _ (Or.inr rfl))
      have eq : mid.read = ⟨[u,v],[v,u],RibbonWord.crossing .neg u v⟩ := ite_eq_right h
      rw [eq]
      rw [show u = _ from zcolor _,show v = _ from pcolor _]
      rfl
    | negative =>
      have h : slope halfTurn < slope zeroAngle := by rw [slopeπ,slope₀]; norm_num
      let u := regularColor G (p zeroAngle) (reg _ (Or.inl rfl))
      let v := regularColor G (p halfTurn) (reg _ (Or.inr rfl))
      have eq : mid.read = ⟨[u,v],[v,u],RibbonWord.crossing .pos u v⟩ := ite_eq_left h
      rw [eq]
      rw [show u = _ from zcolor _,show v = _ from pcolor _]
      rfl
  obtain ⟨w,hw,word⟩ := three_slices a b d
    (isolated_word a rfl rfl firstRead) (isolated_word b rfl rfl midRead) (isolated_word d rfl rfl lastRead)
  have equiv : WordEquiv true w.readWord (s.curledCircleWord X) := by
    rw [word]
    change WordEquiv true _ ((RibbonWord.cupNeg X).comp (cross.comp (RibbonWord.capNeg X)))
    apply WordEquiv.comp
    · exact (WordEquiv.tensorUnitRight _).trans (.tensorUnitLeft _)
    · apply WordEquiv.comp
      · exact (WordEquiv.tensorUnitRight _).trans (.tensorUnitLeft _)
      · exact (WordEquiv.compId _).trans ((WordEquiv.tensorUnitRight _).trans (.tensorUnitLeft _))
  let e₀ := first.event
  let e₁ := mid.event
  let e₂ := last.event
  change w.events = [e₀,e₁,e₂] at hw
  have complete (e : Event G) : e ∈ w.events ↔ e.Occurs := by
    rw [hw]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact first.occurs
      · exact mid.occurs
      · exact last.occurs
    · intro occurs
      cases e with
      | minimum q =>
        obtain ⟨t,rfl⟩ := surj q
        obtain rfl := eq_of_minOccurs hbb hs X s c r hr core occurs
        exact Or.inl rfl
      | maximum q =>
        obtain ⟨t,rfl⟩ := surj q
        obtain rfl := eq_of_maxOccurs hbb hs X s c r hr core occurs
        exact Or.inr (Or.inr rfl)
      | crossing q v =>
        obtain ⟨t,rfl⟩ := surj q
        obtain ⟨u,rfl⟩ := surj v
        obtain ⟨rfl,rfl⟩ := (over_iff hbb hs X s c r hr core t u).mp occurs
        exact Or.inr (Or.inl rfl)
      | coupon q => exact q.elim0
  have lo : e₀.upper drawing = c.im - r := congrArg Prod.snd posMin
  have ctr : e₁.upper drawing = c.im := congrArg Prod.snd hmid
  have hi : e₂.lower drawing = c.im + r := congrArg Prod.snd posMax
  have lo' : e₀.upper drawing < e₁.lower drawing := by
    change e₀.upper drawing < e₁.upper drawing
    rw [lo,ctr]; linarith
  have hi' : e₁.upper drawing < e₂.lower drawing := by rw [ctr,hi]; linarith
  have both : e₀.upper drawing < e₂.lower drawing := by rw [lo,hi]; linarith
  refine ⟨⟨?_,w,complete,?_⟩,equiv⟩
  · constructor
    · exact w.events.finite_toSet.subset fun e he ↦ (complete e).2 he
    · intro e f he hf hne
      have ev (e : Event G) (he : e.Occurs) : e = e₀ ∨ e = e₁ ∨ e = e₂ := by
        have h := (complete e).2 he
        simpa [hw] using h
      rcases ev e he with rfl | rfl | rfl <;> rcases ev f hf with rfl | rfl | rfl <;> tauto
    · intro q h
      obtain ⟨t,rfl⟩ := surj q
      rcases critical hbb hs X s c r hr core h with rfl | rfl
      · exact Or.inl first.occurs
      · exact Or.inr last.occurs
    · intro q h
      obtain ⟨t,rfl⟩ := surj q
      obtain rfl := eq_of_minOccurs hbb hs X s c r hr core h
      exact minSecond hbb hs X s c r hr core
    · intro q h
      obtain ⟨t,rfl⟩ := surj q
      obtain rfl := eq_of_maxOccurs hbb hs X s c r hr core h
      exact maxSecond hbb hs X s c r hr core
  · simpa [hw,List.pairwise_cons] using And.intro (And.intro lo' both) hi'

end
end Turaev94.KirbyCalculus.KirbySign
