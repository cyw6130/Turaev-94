/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedFeature
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.List.OfFn

/-!
# Boundary colors of horizontal fibers in a collar

The height inverse at each free end gives a branch on the slab side of the boundary.
Compactness excludes every other core point. These branch and cut arguments also
appear in the projection packet's BoundaryFibers, BoundaryBranches and BoundaryCuts.
Here regularity at the ends follows from genericity of the given slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set Filter CategoryTheory
open scoped Topology

/-- Select the datum at the lower or upper boundary plane. -/
def Base.boundaryValue {α : Type*} (e : Base) (lower upper : α) : α :=
  match e with
  | .bottom => lower
  | .top => upper

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- The free port in slot `i` on the indicated plane. -/
private def freePort (side : Base) : Fin (side.boundaryValue k l) → Port k l G.coupons G.arity :=
  match side with
  | .bottom => Port.input
  | .top => Port.output

/-- The core endpoint at a marked end of a band. -/
private noncomputable def endCorePoint (a : Fin G.bands × Base) : G.CorePoint :=
  ⟨.inl a.1, a.2.coordinate, by cases a.2 <;> norm_num [coreDomain, Base.coordinate]⟩

/-- The core endpoint in a boundary slot. -/
private noncomputable def freeCorePoint (side : Base) (i : Fin (side.boundaryValue k l)) : G.CorePoint :=
  G.endCorePoint (G.ends.symm (G.freePort side i))

private theorem freeCorePoint_mem_standardInterval (side : Base) (i : Fin (side.boundaryValue k l)) :
    let p := G.freeCorePoint side i
    G.coreCurve p.1 p.2 ∈ standardInterval i side.coordinate := by
  let a := G.ends.symm (G.freePort side i)
  have hb : G.coreCurve (G.endCorePoint a).1 (G.endCorePoint a).2 ∈ (G.band a.1).base a.2 :=
    ⟨1/2, by norm_num, rfl⟩
  rw [G.base_eq, show G.ends (a.1,a.2) = G.freePort side i from G.ends.apply_symm_apply _] at hb
  cases side <;> exact hb

/-- Every core point on a boundary plane is the endpoint at one of its free ports. -/
private theorem exists_freeCorePoint_eq_of_height_eq (side : Base) (p : G.CorePoint)
    (hz : (G.location p).2 = side.coordinate) : ∃ i, G.freeCorePoint side i = p := by
  obtain ⟨b | a,u⟩ := p
  · have hu : u.val ∈ Icc (0 : ℝ) 1 := u.property
    have notInterior : u.val ∉ Ioo (0 : ℝ) 1 := by
      intro h
      have h' := RibbonSurface.core_height_mem_Ioo (G := G) (p := ⟨.inl b,u⟩) h
      change (G.location ⟨.inl b,u⟩).2 ∈ Ioo 0 1 at h'
      rw [hz] at h'
      cases side <;> simp [Base.coordinate] at h'
    obtain ⟨e,he⟩ : ∃ e : Base, u.val = e.coordinate := by
      by_cases h : u.val = 0
      · exact ⟨.bottom,h⟩
      · exact ⟨.top,hu.2.eq_of_not_lt (fun h' ↦ notInterior ⟨hu.1.lt_of_ne (Ne.symm h),h'⟩)⟩
    have hp : G.endCorePoint (b,e) = ⟨.inl b,u⟩ := congrArg (Sigma.mk _) (Subtype.ext he.symm)
    have mem : G.coreCurve (.inl b) u ∈ (G.band b).base e :=
      ⟨1/2, by norm_num, congrArg (fun v ↦ (G.band b).param (1/2,v)) he.symm⟩
    cases hport : G.ends (b,e) with
    | input i =>
      rw [G.base_eq, hport] at mem
      cases side with
      | bottom => exact ⟨i, (congrArg G.endCorePoint (G.ends.symm_apply_eq.mpr hport.symm)).trans hp⟩
      | top => exact (zero_ne_one (mem.2.2.symm.trans hz)).elim
    | output j =>
      rw [G.base_eq, hport] at mem
      cases side with
      | top => exact ⟨j, (congrArg G.endCorePoint (G.ends.symm_apply_eq.mpr hport.symm)).trans hp⟩
      | bottom => exact (one_ne_zero (mem.2.2.symm.trans hz)).elim
    | coupon q side' i =>
      have hc := G.coupon_interior q ((G.band_coupon b q _).mpr ⟨e,side',i,hport,mem⟩).2
      change (G.location ⟨.inl b,u⟩).2 ∈ Ioo 0 1 at hc
      rw [hz] at hc
      cases side <;> simp [Base.coordinate] at hc
  · have hi := RibbonSurface.core_height_mem_Ioo (G := G) (p := ⟨.inr a,u⟩) trivial
    change (G.location ⟨.inr a,u⟩).2 ∈ Ioo 0 1 at hi
    rw [hz] at hi
    cases side <;> simp [Base.coordinate] at hi

private theorem deriv_pos_iff_end_eq {f : ℝ → ℝ} (e side : Base)
    (hf : DifferentiableAt ℝ f e.coordinate) (reg : deriv f e.coordinate ≠ 0)
    (maps : MapsTo f (Icc 0 1) (Icc 0 1)) (he : f e.coordinate = side.coordinate) :
    0 < deriv f e.coordinate ↔ e = side := by
  have slope := hasDerivAt_iff_tendsto_slope_left_right.mp hf.hasDerivAt
  cases e <;> cases side
  · apply iff_of_true _ rfl
    apply lt_of_le_of_ne _ reg.symm
    apply ge_of_tendsto slope.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu
    exact (slope_nonneg_iff_of_le hu.1.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).1)
  · apply iff_of_false _ (by decide)
    apply not_lt_of_ge
    apply le_of_tendsto slope.2
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu
    exact (slope_nonpos_iff_of_le hu.1.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).2)
  · apply iff_of_false _ (by decide)
    apply not_lt_of_ge
    apply le_of_tendsto slope.1
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
    rw [slope_comm]
    exact (slope_nonpos_iff_of_le hu.2.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).1)
  · apply iff_of_true _ rfl
    apply lt_of_le_of_ne _ reg.symm
    apply ge_of_tendsto slope.1
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
    rw [slope_comm]
    exact (slope_nonneg_iff_of_le hu.2.le).mpr (by rw [he]; exact (maps ⟨hu.1.le, hu.2.le⟩).2)

/-- At a free end the height velocity is positive exactly when the lower parameter end
meets the lower plane or the upper parameter end meets the upper plane. -/
private theorem freeCorePoint_tangent (regEnd : ∀ a, (G.tangent (G.endCorePoint a)).2 ≠ 0) (side : Base) (i : Fin (side.boundaryValue k l)) :
    let p := G.freeCorePoint side i
    (G.tangent p).2 ≠ 0 ∧ (0 < (G.tangent p).2 ↔ (G.ends.symm (G.freePort side i)).2 = side) := by
  let a := G.ends.symm (G.freePort side i)
  let f := G.heightFunction (.inl a.1)
  have reg : deriv f a.2.coordinate ≠ 0 := (G.heightFunction_deriv_eq_tangent_snd (G.endCorePoint a)).symm ▸ regEnd a
  have maps : MapsTo f (Icc 0 1) (Icc 0 1) := fun u hu ↦ G.in_slab _
    (G.coreCurve_mem_support ⟨.inl a.1,u,hu⟩)
  have he : f a.2.coordinate = side.coordinate := (G.freeCorePoint_mem_standardInterval side i).2.2
  dsimp only
  rw [← G.heightFunction_deriv_eq_tangent_snd]
  exact ⟨reg, deriv_pos_iff_end_eq a.2 side
    ((G.smooth_projectedCore _).snd.differentiable (by decide) _) reg maps he⟩

end RibbonSurface

private theorem eventually_mem_parameter_interval {f : ℝ → ℝ} {d : ℝ} (side e : Base)
    (hd : HasDerivAt f d side.coordinate) (hne : d ≠ 0) (hs : 0 < d ↔ e = side)
    (hf : f side.coordinate = e.coordinate) :
    ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] side.coordinate, f w ∈ Icc 0 1 := by
  have slope_sign : ∀ᶠ w in 𝓝[≠] side.coordinate,
      (0 < slope f side.coordinate w ↔ e = side) ∧ slope f side.coordinate w ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hd.tendsto_slope.eventually (gt_mem_nhds h)] with w hw
      exact ⟨iff_of_false (not_lt_of_ge hw.le) (fun he ↦ h.not_gt (hs.mpr he)),hw.ne⟩
    · filter_upwards [hd.tendsto_slope.eventually (lt_mem_nhds h)] with w hw
      exact ⟨iff_of_true hw (hs.mp h),hw.ne'⟩
  have bound : ∀ᶠ w in 𝓝 side.coordinate,
      e.coordinate - 1 < f w ∧ f w < e.coordinate + 1 :=
    (continuousAt_const.eventually_lt hd.continuousAt (by rw [hf]; linarith)).and
      (hd.continuousAt.eventually_lt continuousAt_const (by rw [hf]; linarith))
  filter_upwards [(eventually_nhdsWithin_iff.mp slope_sign).filter_mono nhdsWithin_le_nhds,
    bound.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w sign hb hw
  by_cases he : w = side.coordinate
  · rw [he, hf]
    cases e <;> norm_num [Base.coordinate]
  have h := sign he
  rw [slope_def_field, hf] at h
  cases side <;> cases e <;>
    norm_num [Base.coordinate, mem_Icc, div_pos_iff, div_ne_zero_iff] at h hb he hw ⊢ <;>
    grind

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

/-- A height inverse through a free port, with its one-sided parameter bound. -/
private theorem exists_freeCorePoint_height_inverse (regEnd : ∀ a, (G.tangent (G.endCorePoint a)).2 ≠ 0) (side : Base) (i : Fin (side.boundaryValue k l)) :
    let p := G.freeCorePoint side i
    let z := side.coordinate
    let h := G.heightFunction p.1
    ∃ f : ℝ → ℝ, ContinuousAt f z ∧ f z = p.2.val ∧
      (∀ᶠ u in 𝓝 p.2.val, f (h u) = u) ∧
      (∀ᶠ w in 𝓝 z, h (f w) = w) ∧ ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] z, f w ∈ Icc 0 1 := by
  let p := G.freeCorePoint side i
  let e := (G.ends.symm (G.freePort side i)).2
  let h := G.heightFunction p.1
  have hz : h e.coordinate = side.coordinate := (G.freeCorePoint_mem_standardInterval side i).2.2
  have dh : HasStrictDerivAt h (deriv h e.coordinate) e.coordinate :=
    (G.smooth_projectedCore p.1).snd.hasStrictDerivAt (by decide)
  have reg := G.freeCorePoint_tangent regEnd side i
  change (G.tangent p).2 ≠ 0 ∧ (0 < (G.tangent p).2 ↔ e = side) at reg
  rw [← G.heightFunction_deriv_eq_tangent_snd] at reg
  let f := dh.localInverse _ _ _ reg.1
  have df : HasDerivAt f (deriv h e.coordinate)⁻¹ side.coordinate :=
    hz ▸ (dh.to_localInverse reg.1).hasDerivAt
  have left := dh.eventually_left_inverse reg.1
  have fz : f side.coordinate = e.coordinate := hz ▸ left.self_of_nhds
  exact ⟨f,df.continuousAt,fz,left,hz ▸ dh.eventually_right_inverse reg.1,
    eventually_mem_parameter_interval side e df (inv_ne_zero reg.1)
      (inv_pos.trans reg.2) fz⟩

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- The tangent sign at a free end agrees with the incidence convention of the coloring. -/
private theorem regularColor_freeCorePoint (regEnd : ∀ a, (G.surface.tangent (G.surface.endCorePoint a)).2 ≠ 0) (side : Base) (i : Fin (side.boundaryValue s.length t.length)) :
    regularColor G (G.surface.freeCorePoint side i) (G.surface.freeCorePoint_tangent regEnd side i).1 =
      G.surface.signedColor G.bandColor (G.surface.freePort side i) := by
  have ⟨hr,hs⟩ := G.surface.freeCorePoint_tangent regEnd side i
  unfold regularColor RibbonSurface.signedColor
  unfold RibbonSurface.freeCorePoint at *
  generalize G.surface.ends.symm (G.surface.freePort side i) = a at *
  obtain ⟨b,e⟩ := a
  let v := (G.surface.tangent (G.surface.endCorePoint (b,e))).2
  change 0 < v ↔ e = side at hs
  change v ≠ 0 at hr
  change (if 0 < G.surface.direction (.inl b) * v then SignedColor.up (G.bandColor b)
    else .down (G.bandColor b)) = _
  rcases lt_or_gt_of_ne hr with hn | hp <;>
    cases side <;> cases e <;> cases hb : (G.surface.band b).start <;>
    simp_all [RibbonSurface.direction, RibbonSurface.freePort] <;> linarith

end StandardProjection

namespace RibbonSurface

variable {k l : ℕ} (G : RibbonSurface k l)

private theorem eventually_free_branches_exhaust (side : Base)
    (f : Fin (side.boundaryValue k l) → ℝ → ℝ)
    (left : ∀ i, let p := G.freeCorePoint side i
      ∀ᶠ u in 𝓝 p.2.val, f i (G.heightFunction p.1 u) = u) :
    ∀ᶠ w in 𝓝 side.coordinate, ∀ p : G.CorePoint, (G.location p).2 = w →
      ∃ i, p.1 = (G.freeCorePoint side i).1 ∧ p.2.val = f i w := by
  let J := Icc (0 : ℝ) 1
  let h (r : G.Strand) (v : J) := G.heightFunction r v.val
  have near (r : G.Strand) : ∀ᶠ w in 𝓝 side.coordinate, ∀ v : J, h r v = w →
      ∃ i, r = (G.freeCorePoint side i).1 ∧ v.val = f i (h r v) := by
    have closed : IsClosedMap (h r) :=
      ((G.smooth_projectedCore r).snd.continuous.comp continuous_subtype_val).isClosedMap
    apply closed.eventually_nhds_fiber
    intro v hv
    cases r with
    | inl b =>
      let p : G.CorePoint := ⟨.inl b,v⟩
      obtain ⟨i,hi⟩ := G.exists_freeCorePoint_eq_of_height_eq side p hv
      have eq := congrArg Sigma.fst hi
      have hl := left i
      dsimp only at hl
      rw [hi] at hl
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hl] with u hu
      exact ⟨i,eq.symm,hu.symm⟩
    | inr a =>
      have hmem := G.annulus_interior a (mem_image_of_mem (G.annulus a).param
        (show (v.val,(1/2 : ℝ)) ∈ unitSquare from ⟨v.property,by norm_num⟩))
      change h (.inr a) v ∈ Ioo 0 1 at hmem
      rw [hv] at hmem
      cases side <;> simp [Base.coordinate] at hmem
  filter_upwards [eventually_all.mpr near] with w hw p hp
  exact hp ▸ hw p.1 ⟨p.2.val, (by obtain ⟨b|a,u⟩ := p; exacts [u.property,⟨u.property.1,u.property.2.le⟩])⟩ hp

private theorem freeCorePoint_strictMono (side : Base) :
    StrictMono fun i ↦ (G.location (G.freeCorePoint side i)).1 := by
  intro i j hij
  have lo := (G.freeCorePoint_mem_standardInterval side i).1.2
  have hi := (G.freeCorePoint_mem_standardInterval side j).1.1
  have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  change (G.location (G.freeCorePoint side i)).1 ≤ _ at lo
  change _ ≤ (G.location (G.freeCorePoint side j)).1 at hi
  linarith only [lo,hi,hstep]

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} (G : ColoredRibbonSurface C s t)

/-- Every sufficiently close cut on the slab side of a boundary plane exists and
reads exactly its prescribed signed boundary word. -/
theorem eventually_exists_cut_of_generic (D : StandardProjection G) (hD : D.IsGeneric) (side : Base) :
    ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1] side.coordinate,
      ∃ L : CutContext G w univ, L.colors = side.boundaryValue s t := by
  let P := G.surface
  let n := side.boundaryValue s.length t.length
  let p := P.freeCorePoint side
  let z := side.coordinate
  have regEnd (a : Fin P.bands × Base) : (P.tangent (P.endCorePoint a)).2 ≠ 0 := by
    intro h
    have ex := hD.critical_extremum _ h
    have bad : ¬ P.InteriorParameter (P.endCorePoint a) := by
      change a.2.coordinate ∉ Ioo 0 1
      cases a.2 <;> simp [Base.coordinate]
    exact ex.elim (fun h ↦ bad h.1) (fun h ↦ bad h.1)
  choose f cont fz left right adm using P.exists_freeCorePoint_height_inverse regEnd side
  let x (i : Fin n) (w : ℝ) := (P.projectedCore (p i).1 (f i w)).1
  have cx (i : Fin n) : ContinuousAt (x i) z :=
    (P.smooth_projectedCore _).fst.continuous.continuousAt.comp (cont i)
  have ord (i j : Fin n) : ∀ᶠ w in 𝓝 z, i < j → x i w < x j w := by
    by_cases hij : i < j
    · have h : x i z < x j z := by
        dsimp only [x,z]
        rw [fz, fz]
        exact P.freeCorePoint_strictMono side hij
      exact ((cx i).eventually_lt (cx j) h).mono fun _ hw _ ↦ hw
    · exact Eventually.of_forall fun _ h ↦ (hij h).elim
  let v (i : Fin n) w := deriv (P.heightFunction (p i).1) (f i w)
  have vz (i : Fin n) : v i z = (P.tangent (p i)).2 := by
    dsimp only [v,z]
    rw [fz]
    exact P.heightFunction_deriv_eq_tangent_snd _
  have sign (i : Fin n) : ∀ᶠ w in 𝓝 z, v i w ≠ 0 ∧
      (0 < P.direction (p i).1 * v i w ↔ 0 < P.direction (p i).1 * (P.tangent (p i)).2) := by
    let d := P.direction (p i).1
    have cv : ContinuousAt (v i) z := ((P.smooth_projectedCore _).snd.continuous_deriv
      (by simp)).continuousAt.comp (cont i)
    have reg := (P.freeCorePoint_tangent regEnd side i).1
    have cd : ContinuousAt (fun w ↦ d * v i w) z := continuousAt_const.mul cv
    have dn : d ≠ 0 := by
      change (if _ then (1 : ℝ) else -1) ≠ 0
      split <;> norm_num
    have stable : ∀ᶠ w in 𝓝 z, (0 < d * v i w ↔ 0 < d * v i z) := by
      rcases lt_or_gt_of_ne (mul_ne_zero dn ((vz i) ▸ reg)) with h | h
      · exact (cd.eventually_lt continuousAt_const h).mono fun _ hw ↦
          iff_of_false hw.not_gt h.not_gt
      · exact (continuousAt_const.eventually_lt cd h).mono fun _ hw ↦ iff_of_true hw h
    rw [vz i] at stable
    exact (cv.eventually_ne ((vz i) ▸ reg)).and stable
  have near := (P.eventually_free_branches_exhaust side f left).and
    ((eventually_all.mpr right).and ((eventually_all.mpr sign).and
      (eventually_all.mpr fun i ↦ eventually_all.mpr (ord i))))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, eventually_all.mpr adm]
    with w ⟨exhaust,hr,hs,ho⟩ ha
  let g (i : Fin n) : P.CorePoint := ⟨(p i).1, f i w, ha i⟩
  have reg (i : Fin n) : (P.tangent (g i)).2 ≠ 0 :=
    (P.heightFunction_deriv_eq_tangent_snd (g i)) ▸ (hs i).1
  let L : CutContext G w univ := {
    points := List.ofFn g
    ordered := List.pairwise_ofFn.mpr fun {i j} ↦ ho i j
    complete := by
      intro q
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨hr i,mem_univ _⟩
      · rintro ⟨hq,_⟩
        obtain ⟨i,hi,hu⟩ := exhaust q hq
        refine ⟨i,Sigma.ext hi.symm ?_⟩
        obtain ⟨r,u⟩ := q
        dsimp only at hi hu
        subst r
        exact heq_of_eq (Subtype.ext hu.symm)
    regular := by
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact reg i }
  have color (i : Fin n) : regularColor G (g i) (reg i) =
      P.signedColor G.bandColor (P.freePort side i) := by
    rw [← regularColor_freeCorePoint G regEnd side i]
    unfold regularColor
    exact if_congr ((P.heightFunction_deriv_eq_tangent_snd (g i)) ▸ (hs i).2) rfl rfl
  refine ⟨L,?_⟩
  have read : L.colors = List.ofFn (fun i ↦ P.signedColor G.bandColor (P.freePort side i)) := by
    apply List.ext_getElem
    · simp [L,CutContext.colors,n]
    · intro j hj hj'
      simp only [L,CutContext.colors,List.getElem_map,List.getElem_attach,List.getElem_ofFn]
      exact color _
  rw [read]
  cases side with
  | bottom => exact (congrArg List.ofFn (funext G.input_colors)).trans List.ofFn_getElem
  | top => exact (congrArg List.ofFn (funext G.output_colors)).trans List.ofFn_getElem

end StandardProjection

end Turaev94.RibbonGraphs
