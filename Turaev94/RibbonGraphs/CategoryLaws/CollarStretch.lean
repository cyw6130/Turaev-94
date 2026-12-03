/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Composition
public import Turaev94.RibbonGraphs.Vertical
import Turaev94.RibbonGraphs.CategoryProofs.IdentityHeight

/-!
# Differential of the collar stretch

Distances are measured from the plane on which the vertical identity is
inserted. Outside the chosen collar the endpoint and its differential are
exactly the affine compression. Inside the collar the stretch preserves
both horizontal coordinates and the depth coordinate of a transverse vector.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

/-- Height measured inward from the indicated plane. -/
def Base.inwardHeight : Base → ℝ → ℝ
  | .bottom, z => z
  | .top, z => 1 - z

/-- The affine offset of the half occupied by the inserted identity. -/
def Base.identityOffset : Base → ℝ
  | .bottom => 0
  | .top => 1/2

/-- The affine offset of the half occupied by the original graph. -/
def Base.graphOffset : Base → ℝ
  | .bottom => 1/2
  | .top => 0

theorem Base.continuous_inwardHeight (e : Base) : Continuous e.inwardHeight := by
  cases e <;> unfold Base.inwardHeight <;> fun_prop

theorem Base.inwardHeight_mem (e : Base) (z : ℝ) :
    e.inwardHeight z ∈ Icc 0 1 ↔ z ∈ Icc 0 1 := by
  cases e with
  | bottom => rfl
  | top =>
    change (0 ≤ 1-z ∧ 1-z ≤ 1) ↔ (0 ≤ z ∧ z ≤ 1)
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem Base.inwardHeight_eq_abs (e : Base) {z : ℝ} (hz : z ∈ Icc 0 1) :
    e.inwardHeight z = |z - e.coordinate| := by
  cases e with
  | bottom => simp only [Base.inwardHeight, Base.coordinate, sub_zero, abs_of_nonneg hz.1]
  | top =>
    rw [Base.coordinate, abs_of_nonpos (sub_nonpos.mpr hz.2)]
    simp [Base.inwardHeight]

/-- Recover a point and vector before affine height compression. -/
def expandTangent (a : ℝ) (x : Space × Space) : Space × Space :=
  ((x.1.1, x.1.2.1, 2*(x.1.2.2-a)), (x.2.1,x.2.2.1,2*x.2.2.2))

theorem expandTangent_compressTangent (a : ℝ) (x : Space × Space) :
    expandTangent a (compressTangent a x) = x := by
  rcases x with ⟨⟨x,y,z⟩,u,v,w⟩
  simp [compressTangent, expandTangent, compressHeight]
  constructor <;> ring

theorem mem_compressTangent_image (a : ℝ) (S : Set (Space × Space)) (x : Space × Space) :
    x ∈ compressTangent a '' S ↔ expandTangent a x ∈ S := by
  constructor
  · rintro ⟨z,h,rfl⟩
    rwa [expandTangent_compressTangent]
  · intro h
    refine ⟨_,h,?_⟩
    rcases x with ⟨⟨x,y,z⟩,u,v,w⟩
    simp [compressTangent, expandTangent, compressHeight]

theorem Base.inwardHeight_expand_graph (e : Base) (x : Space × Space) :
    e.inwardHeight (expandTangent e.graphOffset x).1.2.2 = 2*e.inwardHeight x.1.2.2 - 1 := by
  cases e <;> simp only [expandTangent, Base.graphOffset, Base.inwardHeight] <;> ring

theorem Base.inwardHeight_expand_identity (e : Base) (x : Space × Space) :
    e.inwardHeight (expandTangent e.identityOffset x).1.2.2 = 2*e.inwardHeight x.1.2.2 := by
  cases e <;> simp only [expandTangent, Base.identityOffset, Base.inwardHeight] <;> ring

theorem compressHeight_derivative (a : ℝ) (p v : Space) :
    fderiv ℝ (compressHeight a) p v = (compressTangent a (p,v)).2 := by
  let yz := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let x := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
  let z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz
  let A := x.prod (y.prod ((1/2 : ℝ) • z))
  have eq : compressHeight a = fun p ↦ (0,0,a) + A p := by
    funext p
    simp [A,x,y,z,yz,compressHeight,div_eq_inv_mul]
  rw [eq, (A.hasFDerivAt.const_add _).fderiv]
  simp [A,x,y,z,yz,compressTangent, div_eq_inv_mul]

/-- A height isotopy with the endpoint data used to insert an identity on one plane. -/
structure CollarStretch (e : Base) (d : ℝ) where
  isotopy : AmbientIsotopy
  height : ℝ → ℝ
  mono : StrictMono height
  zero : height 0 = 0
  affine : ∀ z, d ≤ z → height z = 1/2 + z/2
  horizontal : ∀ p, (isotopy.endpoint p).1 = p.1 ∧ (isotopy.endpoint p).2.1 = p.2.1
  inward : ∀ p, e.inwardHeight (isotopy.endpoint p).2.2 = height (e.inwardHeight p.2.2)

namespace CollarStretch

theorem nonempty (e : Base) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) : Nonempty (CollarStretch e d) := by
  cases e with
  | bottom =>
    obtain ⟨I,f,hI,mono,_,hz,aff⟩ := exists_bottom_collar_stretch hd hd'
    exact ⟨⟨I,f,mono,hz,aff,fun p ↦ by rw [hI]; exact ⟨rfl,rfl⟩,
      fun p ↦ by rw [hI]; rfl⟩⟩
  | top =>
    obtain ⟨I,f,hI,mono,_,hz,aff⟩ := exists_top_collar_stretch hd hd'
    refine ⟨⟨I,fun z ↦ 1-f (1-z),fun x y h ↦ sub_lt_sub_left (mono (sub_lt_sub_left h 1)) 1,
      by simp [hz], fun z h ↦ ?_, fun p ↦ by rw [hI]; exact ⟨rfl,rfl⟩, fun p ↦ ?_⟩⟩
    · rw [aff (1-z) (by linarith)]
      ring
    · rw [hI]
      simp [Base.inwardHeight]

variable {e : Base} {d : ℝ} (J : CollarStretch e d)

theorem transverse (p v : Space) : (J.isotopy.tangentEndpoint (p,v)).2.2.1 = v.2.1 := by
  have comp : transverseCoord ∘ J.isotopy.endpoint = transverseCoord := funext fun p ↦ (J.horizontal p).2
  have he := congrArg (fun g : Space → ℝ ↦ fderiv ℝ g p) comp
  rw [fderiv_comp _ (transverseCoord.differentiable _) (J.isotopy.differentiable_endpoint _),
    transverseCoord.fderiv, transverseCoord.fderiv] at he
  exact DFunLike.congr_fun he v

theorem endpoint_eq (p : Space) (h : d ≤ e.inwardHeight p.2.2) :
    J.isotopy.endpoint p = compressHeight e.graphOffset p := by
  have hh := (J.inward p).trans (J.affine _ h)
  refine Prod.ext (J.horizontal p).1 (Prod.ext (J.horizontal p).2 ?_)
  cases e <;> simp only [Base.inwardHeight, Base.graphOffset, compressHeight] at * <;> linarith

theorem tangentEndpoint_eq (p v : Space) (h : d < e.inwardHeight p.2.2) :
    J.isotopy.tangentEndpoint (p,v) = compressTangent e.graphOffset (p,v) := by
  have near : J.isotopy.endpoint =ᶠ[𝓝 p] compressHeight e.graphOffset := by
    have hz : ContinuousAt (fun p : Space ↦ e.inwardHeight p.2.2) p :=
      (e.continuous_inwardHeight.comp continuous_snd.snd).continuousAt
    filter_upwards [continuousAt_const.eventually_lt hz h] with q hq using J.endpoint_eq q hq.le
  exact Prod.ext near.eq_of_nhds ((DFunLike.congr_fun near.fderiv_eq v).trans (compressHeight_derivative ..))

end CollarStretch

end

end Turaev94.RibbonGraphs

