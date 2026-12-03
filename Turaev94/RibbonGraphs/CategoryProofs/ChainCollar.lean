/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryProofs.ChainSlices
import Turaev94.RibbonGraphs.CategoryProofs.ChainWidth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Standard parametrizations at free band ends

First use physical inward height along each longitudinal fiber. Then normalize
the width on the short horizontal slices. Both changes are diffeomorphisms on
their interval fibers and are the identity in the far half of the square.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set
open scoped ContDiff

/-- The product chart at slot `i`, using a width coordinate and a parameter
measured inward from the free end. The ambient plane and the parameter base
determine the two signs of the oriented chart. -/
noncomputable def freeCollarParam {n : ℕ} (i : Fin n) (plane edge : Base)
    (c : ℝ) (p : ℝ × ℝ) : Space :=
  ((i.val : ℝ)+1-1/10 + plane.atDistance (edge.atDistance p.1)/5, 0, plane.atDistance (c*p.2))

private noncomputable def unitWidth {n : ℕ} (i : Fin n) (plane edge : Base) (p : Space) : ℝ :=
  edge.atDistance (plane.atDistance (5*(p.1-((i.val : ℝ)+1-1/10))))

private theorem image_unitWidth {n : ℕ} (i : Fin n) (e a : Base) (z : ℝ) :
    unitWidth i e a '' standardInterval i z = Icc 0 1 := by
  ext u
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact a.mapsTo_atDistance (e.mapsTo_atDistance ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
  · intro hu
    let v := e.atDistance (a.atDistance u)
    have hv := e.mapsTo_atDistance (a.mapsTo_atDistance hu)
    change v ∈ Icc 0 1 at hv
    refine ⟨((i.val:ℝ)+1-1/10+v/5,0,z),⟨⟨by linarith [hv.1],by linarith [hv.2]⟩,rfl,rfl⟩,?_⟩
    change a.atDistance (e.atDistance (5*((i.val+1-1/10+v/5)-(i.val+1-1/10)))) = u
    rw [show 5*(((i.val:ℝ)+1-1/10+v/5)-(i.val+1-1/10)) = v by ring,e.atDistance_involutive,
      a.atDistance_involutive]

namespace RibbonSurface

variable (G : RibbonSurface k l) (e : Base) (i : Fin (e.slots k l))

private theorem normalized_width_deriv_pos (g : IntervalReparam) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let a := (G.freeEnd e i).2
    0 < deriv (fun u ↦ unitWidth i e a (G.inwardChart e i g (u,0))) x := by
  let b := G.freeEnd e i
  let B := G.band b.1
  let p := (x,b.2.coordinate)
  let D := fderiv ℝ B.param p
  let raw (u : ℝ) := B.param (u,b.2.coordinate)
  let w := unitWidth i e b.2
  have smooth (P : ℝ → Space) (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (fun u ↦ w (P u)) := by
    dsimp [w,unitWidth,Base.atDistance]; fun_prop
  have hs := smooth (fun u ↦ G.inwardChart e i g (u,0)) ((G.contDiff_inwardChart e i g).comp (contDiff_id.prodMk contDiff_const))
  have width := ((B.smooth.differentiable (by decide) p).hasFDerivAt.fst.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x b.2.coordinate)))
  have hd : HasDerivAt (fun u ↦ w (raw u))
      ((5*(D (1,0)).1*e.inwardSign)*b.2.inwardSign) x := by
    have shift : HasDerivAt (fun u ↦ (raw u).1-((i.val:ℝ)+1-1/10)) (D (1,0)).1 x :=
      width.sub_const _
    have first : HasDerivAt (fun u ↦ e.atDistance (5*((raw u).1-((i.val:ℝ)+1-1/10))))
        (5*(D (1,0)).1*e.inwardSign) x :=
      ((shift.const_mul 5).mul_const e.inwardSign).const_add e.coordinate
    exact (first.mul_const b.2.inwardSign).const_add b.2.coordinate
  have eq (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : G.inwardChart e i g (u,0) = raw u := by
    simp [inwardChart,g.at_zero u hu,Base.atDistance_zero,raw,b,B]
  have d := (hd.hasDerivWithinAt.congr_of_mem (fun u hu ↦ congrArg w (eq u hu)) hx).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)
  change derivWithin (fun u ↦ w (G.inwardChart e i g (u,0))) (Icc 0 1) x = _ at d
  rw [(hs.differentiable (by decide) x).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)] at d
  dsimp only
  rw [d]
  have hvol : 0 < (D (1,0)).1*(D (0,1)).2.2 := G.freeEnd_width_mul_height_pos e i x hx
  have hdir := G.deriv_inwardHeight_pos e i x hx
  rw [G.deriv_inwardHeight_zero] at hdir
  change 0 < (D (0,1)).2.2*b.2.inwardSign*e.inwardSign at hdir
  let sign := b.2.inwardSign*e.inwardSign
  have hu : 0 < (D (1,0)).1*sign := by
    have prod := mul_pos hvol hdir
    have fac : 0 < ((D (1,0)).1*sign) * ((D (0,1)).2.2)^2 := by
      dsimp [sign]; nlinarith only [prod]
    exact pos_of_mul_pos_left fac (sq_nonneg _)
  dsimp [sign] at hu
  nlinarith only [hu]

/-- Give a genuine free end affine width and height parameters at any sufficiently
large prescribed speed. The two fiber changes extend smoothly to the entire plane. -/
theorem exists_freeEnd_affine_collar :
    ∃ M > 0, ∀ c ≥ M, ∃ (g h : IntervalReparam) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) δ,
        G.inwardChart e i g (h.toFun (t,x),t) = freeCollarParam i e (G.freeEnd e i).2 c (x,t)) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (1/2:ℝ) 1, g.toFun (x,t) = t ∧ h.toFun (t,x) = x := by
  obtain ⟨M,hM,long⟩ := G.exists_freeEnd_height_reparam e i
  refine ⟨M,hM,fun c hc ↦ ?_⟩
  obtain ⟨f,d,hd,hf,inv⟩ := long c hc
  let g : IntervalReparam := ⟨f,hf,fun x hx ↦ (inv x hx).1,fun x hx ↦ (inv x hx).2.1⟩
  obtain ⟨a,ha,_,slices⟩ := G.exists_inwardChart_full_slices e i g (hM.trans_le hc) hd
    (fun x hx ↦ (inv x hx).2.2.1)
  let edge := (G.freeEnd e i).2
  let P := G.inwardChart e i g
  let w (q : ℝ × ℝ) := unitWidth i e edge (P (q.2,q.1))
  have ps := G.contDiff_inwardChart e i g
  have ws : ContDiff ℝ ∞ w := by
    have sm : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ P (q.2,q.1)) := ps.comp (contDiff_snd.prodMk contDiff_fst)
    dsimp [w,unitWidth,Base.atDistance]
    fun_prop
  let dw (p : ℝ × ℝ) := fderiv ℝ w (p.2,p.1) (0,1)
  have vel (x t : ℝ) : deriv (fun u ↦ w (t,u)) x = dw (x,t) :=
    ((ws.differentiable (by decide) (t,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
  have dc : Continuous dw := ((ws.continuous_fderiv (by decide)).comp
    (continuous_snd.prodMk continuous_fst)).clm_apply continuous_const
  obtain ⟨v,hv,speed⟩ := exists_pos_strip_subset (isOpen_lt (continuous_const (y := (0:ℝ))) dc) (by
    intro x hx
    change 0 < dw (x,0)
    rw [← vel]
    exact G.normalized_width_deriv_pos e i g x hx)
  have cover (t : ℝ) (ht : t ∈ Icc (0:ℝ) (min a v)) :
      (fun x ↦ w (t,x)) '' Icc 0 1 = Icc 0 1 := by
    calc
      _ = unitWidth i e edge '' ((fun x ↦ P (x,t)) '' Icc 0 1) := (image_image (unitWidth i e edge) (fun x ↦ P (x,t)) (Icc 0 1)).symm
      _ = _ := by rw [show (fun x ↦ P (x,t)) '' Icc 0 1 = _ from slices t ⟨ht.1,ht.2.trans (min_le_left ..)⟩,image_unitWidth]
  obtain ⟨h,z,hz,strip,far⟩ := exists_transverse_reparam ws (lt_min ha hv) cover
    (fun t ht x hx ↦ (vel x t).symm ▸ speed x hx t ⟨ht.1,ht.2.trans (min_le_right ..)⟩)
  refine ⟨g,h,min (min z a) 1,lt_min (lt_min hz ha) zero_lt_one,?_,
    fun x hx t ht ↦ ⟨(inv x hx).2.2.2 t ht,far t ht x hx⟩⟩
  intro x hx t ht
  have ta : t ≤ a := ht.2.trans ((min_le_left ..).trans (min_le_right ..))
  have tz : t ≤ z := ht.2.trans ((min_le_left ..).trans (min_le_left ..))
  let q := P (h.toFun (t,x),t)
  have hq : q ∈ standardInterval i (e.atDistance (c*t)) := (slices t ⟨ht.1,ta⟩) ▸
    mem_image_of_mem (fun u ↦ P (u,t)) ((h.bijective t ⟨ht.1,ht.2.trans (min_le_right ..)⟩).mapsTo hx)
  have hu := strip t ⟨ht.1,tz⟩ x hx
  change edge.atDistance (e.atDistance (5*(q.1-(i.val+1-1/10)))) = x at hu
  have hw := congrArg e.atDistance ((edge.atDistance_involutive _).symm.trans (congrArg edge.atDistance hu))
  rw [e.atDistance_involutive] at hw
  exact Prod.ext (by change q.1 = (i.val:ℝ)+1-1/10+e.atDistance (edge.atDistance x)/5; linarith)
    (Prod.ext hq.2.1 hq.2.2)

end RibbonSurface

end Turaev94.RibbonGraphs
