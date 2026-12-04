/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Projection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Finset.Sort

/-!
# Core heights and cut fibers

Interior heights, regular cut fibers, and the ordered ends at boundary and coupon bases.

The private lemmas are taken from the generic slicing proof at commit
`1b209bc`, restricted to the dependencies of the component-marked slicing.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface
open Set Filter
open scoped ContDiff Topology
variable {k l : ℕ} (G : RibbonSurface k l)

private theorem contDiff_coreCurve (r : G.Strand) : ContDiff ℝ ∞ (G.coreCurve r) := by
  cases r with
  | inl b => exact (G.band b).smooth.comp (contDiff_const.prodMk contDiff_id)
  | inr a => exact (G.annulus a).smooth.comp (contDiff_id.prodMk contDiff_const)

/-- A middle point of a band can lie on a boundary plane only at a free base. -/
private theorem core_height_interior {p : G.CorePoint} (hp : G.InteriorParameter p) :
    (G.coreCurve p.1 p.2.val).2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨b | a, t⟩ := p
  · let x := (G.band b).param (1/2, t.val)
    have ht : t.val ∈ Ioo (0 : ℝ) 1 := hp
    have hs : ((1/2 : ℝ), t.val) ∈ unitSquare := ⟨by norm_num, t.property⟩
    have hband : x ∈ (G.band b).support := mem_image_of_mem _ hs
    have hG : x ∈ G.support := Or.inl (Or.inl (mem_iUnion.mpr ⟨b, hband⟩))
    have hi := G.in_slab x hG
    have free : ¬ (x.2.2 = 0 ∨ x.2.2 = 1) := by
      intro h
      obtain ⟨b', e, hb', _⟩ := G.exists_free_base hG h
      obtain rfl : b = b' := by
        by_contra ne
        exact disjoint_left.mp (G.disjoint_bands ne) hband ((G.band b').base_subset_support e hb')
      obtain ⟨u, hu, he⟩ := hb'
      have he' : (u, e.coordinate) ∈ unitSquare := ⟨hu, by cases e <;> norm_num [Base.coordinate]⟩
      have eq := congrArg Prod.snd ((G.band b).embedding he' hs he)
      cases e with
      | bottom => exact ht.1.ne eq
      | top => exact ht.2.ne eq.symm
    exact ⟨hi.1.lt_of_ne (fun h ↦ free (.inl h.symm)), hi.2.lt_of_ne (fun h ↦ free (.inr h))⟩
  · have ht : t.val ∈ Ico (0 : ℝ) 1 := t.property
    apply G.annulus_interior a
    exact mem_image_of_mem _ (show (t.val, (1/2 : ℝ)) ∈ unitSquare from
      ⟨⟨ht.1, ht.2.le⟩, by norm_num⟩)

end Turaev94.RibbonGraphs.RibbonSurface

namespace Turaev94.RibbonGraphs.RibbonSurface
open Set Filter
open scoped Topology
variable {k l : ℕ} (G : RibbonSurface k l)

private theorem eventually_depth_zero {c : ℝ → Space} {t : ℝ}
    (hc : ContinuousAt c t) (hs : MapsTo c (Icc 0 1) G.support)
    (hz : (c t).2.2 = 0 ∨ (c t).2.2 = 1) :
    ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] t, (c v).2.1 = 0 := by
  obtain ⟨δ, hδ, _, lower, upper⟩ := G.collars
  obtain lo | hi := hz
  · have near : ∀ᶠ v in 𝓝 t, (c v).2.2 < δ :=
      hc.snd.snd.eventually_lt continuousAt_const (lo.trans_lt hδ)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hmem
    have hg := hs hmem
    obtain ⟨_, he⟩ := (lower (c v) ⟨(G.in_slab _ hg).1, hv.le⟩).mp hg
    exact he.2.1
  · have near : ∀ᶠ v in 𝓝 t, 1 - δ < (c v).2.2 :=
      continuousAt_const.eventually_lt hc.snd.snd (hi ▸ sub_lt_self 1 hδ)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hmem
    have hg := hs hmem
    obtain ⟨_, he⟩ := (upper (c v) ⟨hv.le, (G.in_slab _ hg).2⟩).mp hg
    exact he.2.1

/-- The velocity in the depth direction vanishes on a core at a free end. -/
private theorem deriv_depth_eq_zero {c : ℝ → Space} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hc : DifferentiableAt ℝ c t) (hs : MapsTo c (Icc 0 1) G.support)
    (hz : (c t).2.2 = 0 ∨ (c t).2.2 = 1) : deriv (fun v ↦ (c v).2.1) t = 0 := by
  have he : (fun v ↦ (c v).2.1) =ᶠ[𝓝[Icc 0 1] t] fun _ ↦ (0 : ℝ) :=
    G.eventually_depth_zero hc.continuousAt hs hz
  have hh := (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem he ht
  have hu := uniqueDiffOn_Icc_zero_one t ht
  exact (hc.snd.fst.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hh.derivWithin hu)

/-- At a free base the two width derivatives perpendicular to the interval vanish. -/
private theorem width_tangent {b : Fin G.bands} {e : Base} {z : ℝ}
    (free : ∀ p ∈ (G.band b).base e, p.2 = (0,z)) :
    (fderiv ℝ (G.band b).param (1/2, e.coordinate) (1,0)).2 = (0,0) := by
  let B := G.band b
  have hd := (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt
    (1/2 : ℝ) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ e.coordinate))
  have hpair := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (1/2 : ℝ) hd
  have he : (fun x : ℝ ↦ (B.param (x,e.coordinate)).2) =ᶠ[𝓝 (1/2 : ℝ)] fun _ ↦ (0,z) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)]
      with x hx
    exact free _ ⟨x, hx, rfl⟩
  exact hpair.unique ((hasDerivAt_const _ (0,z)).congr_of_eventuallyEq he)

/-- At every input or output the derivative of the actual core height is nonzero. -/
private theorem deriv_heightFunction_ne_zero_of_free {b : Fin G.bands} {e : Base}
    (free : (∃ i, G.ends (b,e) = .input i) ∨ (∃ j, G.ends (b,e) = .output j)) :
    deriv (G.heightFunction (.inl b)) e.coordinate ≠ 0 := by
  let B := G.band b
  let r : G.Strand := .inl b
  let t := e.coordinate
  have ht : t ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [t, Base.coordinate]
  have hm : (1/2 : ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨z, hz, base⟩ : ∃ z : ℝ, (z = 0 ∨ z = 1) ∧
      ∀ p ∈ B.base e, p.2 = (0,z) := by
    rcases free with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨0, Or.inl rfl, fun p hp ↦ ?_⟩
      have he : p ∈ standardInterval i 0 := by simpa only [B, G.base_eq, hi] using hp
      exact Prod.ext he.2.1 he.2.2
    · refine ⟨1, Or.inr rfl, fun p hp ↦ ?_⟩
      have he : p ∈ standardInterval j 1 := by simpa only [B, G.base_eq, hj] using hp
      exact Prod.ext he.2.1 he.2.2
  have wy := G.width_tangent base
  have hs : MapsTo (G.coreCurve r) (Icc 0 1) G.support := by
    intro v hv
    exact Or.inl (Or.inl (mem_iUnion.mpr ⟨b, mem_image_of_mem _
      (show ((1/2 : ℝ), v) ∈ unitSquare from ⟨hm, hv⟩)⟩))
  have hend : (G.coreCurve r t).2.2 = z :=
    congrArg Prod.snd (base _ ⟨1/2, hm, rfl⟩)
  have hc := G.contDiff_coreCurve r
  have dy := G.deriv_depth_eq_zero ht (hc.differentiable (by decide) t) hs (hend ▸ hz)
  let L := fderiv ℝ B.param (1/2,t)
  have hd : HasDerivAt (G.coreCurve r) (L (0,1)) t :=
    (B.smooth.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (1/2 : ℝ)).prodMk (hasDerivAt_id t))
  have hpair := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  have d₁ : (L (0,1)).2.1 = 0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    t hpair).deriv.symm.trans dy
  intro dz
  have d₂ : (L (0,1)).2.2 = 0 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt
    t hpair).deriv.symm.trans dz
  obtain ⟨n, _, hb, _⟩ := G.orientation
  have pos := hb b (1/2,t) ⟨hm, ht⟩
  change 0 < orientedVolume (L (1,0)) (L (0,1)) _ at pos
  have wy' : (L (1,0)).2 = (0,0) := wy
  simp only [orientedVolume, wy', d₁, d₂, mul_zero, zero_mul, sub_zero, sub_self,
    add_zero, lt_self_iff_false] at pos

end Turaev94.RibbonGraphs.RibbonSurface

namespace Turaev94.RibbonGraphs
open CategoryTheory Set
open scoped ContDiff
namespace RibbonSurface
variable {k l : ℕ} (G : RibbonSurface k l)

private theorem contDiff_projectedCore (r : G.Strand) : ContDiff ℝ ∞ (G.projectedCore r) := by
  have h : ContDiff ℝ ∞ picture := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  apply h.comp
  cases r with
  | inl b => exact (G.band b).smooth.comp (contDiff_const.prodMk contDiff_id)
  | inr a => exact (G.annulus a).smooth.comp (contDiff_id.prodMk contDiff_const)

/-- The vertical component of the projected velocity is the derivative of height. -/
private theorem deriv_heightFunction (p : G.CorePoint) :
    deriv (G.heightFunction p.1) p.2.val = (G.tangent p).2 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p.2.val
    (((G.contDiff_projectedCore p.1).differentiable (by decide)) p.2.val).hasDerivAt).deriv

private theorem ordConnected_coreDomain (r : G.Strand) : OrdConnected (G.coreDomain r) := by
  cases r <;> first | exact ordConnected_Icc | exact ordConnected_Ico

end RibbonSurface
namespace StandardProjection
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Each horizontal tangent contributes a minimum or maximum to the event set. -/
private theorem IsGeneric.finite_critical_points (h : D.IsGeneric) :
    {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}.Finite := by
  have hmin : {p : G.surface.CorePoint | (Event.minimum p).Occurs}.Finite :=
    h.finite.preimage (f := Event.minimum) (fun _ _ _ _ e ↦ Event.minimum.inj e)
  have hmax : {p : G.surface.CorePoint | (Event.maximum p).Occurs}.Finite :=
    h.finite.preimage (f := Event.maximum) (fun _ _ _ _ e ↦ Event.maximum.inj e)
  exact (hmin.union hmax).subset (fun p hp ↦ h.critical_extremum p hp)

/-- Two visits of a single strand to the same level enclose a horizontal tangent. -/
private theorem exists_critical_between (r : G.surface.Strand)
    {x y : {v : ℝ // v ∈ G.surface.coreDomain r}} (hlt : x.val < y.val)
    (he : G.surface.heightFunction r x = G.surface.heightFunction r y) :
    ∃ p : G.surface.CorePoint, (G.surface.tangent p).2 = 0 ∧
      p.1 = r ∧ x.val < p.2.val ∧ p.2.val < y.val := by
  obtain ⟨u, hu, hd⟩ := exists_deriv_eq_zero hlt
    (G.surface.contDiff_projectedCore r).continuous.snd.continuousOn he
  have hr := (G.surface.ordConnected_coreDomain r).out x.property y.property
    (show u ∈ Icc x.val y.val from ⟨hu.1.le, hu.2.le⟩)
  let p : G.surface.CorePoint := ⟨r, u, hr⟩
  exact ⟨p, (G.surface.deriv_heightFunction p).symm.trans hd, rfl, hu⟩

/-- Each height has finitely many preimages on the disjoint union of the cores. -/
private theorem IsGeneric.finite_level (h : D.IsGeneric) (z : ℝ) :
    {p : G.surface.CorePoint | (G.surface.location p).2 = z}.Finite := by
  let K := {p : G.surface.CorePoint | (G.surface.tangent p).2 = 0}
  have : Finite K := h.finite_critical_points.to_subtype
  let before (p : G.surface.CorePoint) : Set K := {c | c.val.1 = p.1 ∧ c.val.2.val < p.2.val}
  let code (p : G.surface.CorePoint) := (p.1, before p)
  apply Set.Finite.of_injOn (f := code) (t := univ) (fun _ _ ↦ mem_univ _)
    _ Set.finite_univ
  rintro ⟨r, x⟩ hx ⟨r', y⟩ hy he
  obtain rfl : r = r' := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have hz : G.surface.heightFunction r x = G.surface.heightFunction r y := hx.trans hy.symm
  have separates {a b : {v : ℝ // v ∈ G.surface.coreDomain r}} (hab : a.val < b.val)
      (hh : G.surface.heightFunction r a = G.surface.heightFunction r b) :
      before ⟨r, a⟩ ≠ before ⟨r, b⟩ := by
    obtain ⟨p, hp, hr, ha, hb⟩ := exists_critical_between r hab hh
    let c : K := ⟨p, hp⟩
    intro eq
    have hc : c ∈ before ⟨r, a⟩ := eq ▸ (show c ∈ before ⟨r, b⟩ from ⟨hr, hb⟩)
    exact ha.asymm hc.2
  obtain hlt | heq | hgt := lt_trichotomy x.val y.val
  · exact (separates hlt hz hb).elim
  · exact congrArg (Sigma.mk r) (Subtype.ext heq)
  · exact (separates hgt hz.symm hb.symm).elim

/-- A regular portion of a level whose points have distinct abscissae admits its
complete left-to-right enumeration. -/
private theorem IsGeneric.nonempty_cutContext (h : D.IsGeneric) (z : ℝ) (R : Set ℝ)
    (reg : ∀ p : G.surface.CorePoint, (G.surface.location p).2 = z →
      (G.surface.location p).1 ∈ R → (G.surface.tangent p).2 ≠ 0)
    (inj : Set.InjOn (fun p ↦ (G.surface.location p).1)
      {p | (G.surface.location p).2 = z ∧ (G.surface.location p).1 ∈ R}) :
    Nonempty (CutContext G z R) := by
  classical
  let F := {p : G.surface.CorePoint | (G.surface.location p).2 = z ∧
    (G.surface.location p).1 ∈ R}
  have hF : F.Finite := (h.finite_level z).subset fun _ hp ↦ hp.1
  let : Fintype F := hF.fintype
  let : LinearOrder F := LinearOrder.lift' (fun p : F ↦ (G.surface.location p.val).1)
    (fun p q he ↦ Subtype.ext (inj p.property q.property he))
  let points := (Finset.univ : Finset F).sort
  have mem (p : G.surface.CorePoint) : p ∈ points.map Subtype.val ↔ p ∈ F := by
    constructor
    · rintro hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      exact q.property
    · intro hp
      exact List.mem_map.mpr ⟨⟨p, hp⟩, (Finset.mem_sort _).mpr (Finset.mem_univ _), rfl⟩
  exact ⟨{
    points := points.map Subtype.val
    complete := mem
    ordered := List.pairwise_map.mpr (Finset.univ.sortedLT_sort.pairwise)
    regular := fun p hp ↦ reg p ((mem p).mp hp).1 ((mem p).mp hp).2 }⟩

end StandardProjection
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs.RibbonSurface
open Set
variable {k l : ℕ} (G : RibbonSurface k l)

private theorem band_core_mem (b : Fin G.bands) {u : ℝ} (hu : u ∈ Icc 0 1) :
    G.coreCurve (.inl b) u ∈ (G.band b).support :=
  ⟨(1/2,u), ⟨by norm_num, hu⟩, rfl⟩

private theorem annulus_core_mem (a : Fin G.annuli) {u : ℝ} (hu : u ∈ Ico 0 1) :
    G.coreCurve (.inr a) u ∈ (G.annulus a).support :=
  ⟨(u,1/2), ⟨⟨hu.1,hu.2.le⟩, by norm_num⟩, rfl⟩

private theorem core_mem_support (p : G.CorePoint) : G.coreCurve p.1 p.2 ∈ G.support := by
  obtain ⟨b | a,u⟩ := p
  · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨b,G.band_core_mem b u.property⟩))
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨a,G.annulus_core_mem a u.property⟩))

/-- Core parameters include the annular seam exactly once. Distinct parameters
represent distinct points of the embedded collection, also at the ends of bands. -/
private theorem injective_corePoint :
    Function.Injective (fun p : G.CorePoint ↦ G.coreCurve p.1 p.2) := by
  rintro ⟨b | a,u⟩ ⟨d | c,v⟩ h
  all_goals dsimp only at h
  · obtain rfl : b = d := by
      by_contra ne
      exact disjoint_left.mp (G.disjoint_bands ne)
        (G.band_core_mem b u.property) (h.symm ▸ G.band_core_mem d v.property)
    have he := (G.band b).embedding (show ((1/2 : ℝ), u.val) ∈ unitSquare from
      ⟨by norm_num,u.property⟩) (show ((1/2 : ℝ), v.val) ∈ unitSquare from
      ⟨by norm_num,v.property⟩) h
    obtain rfl : u = v := Subtype.ext (congrArg Prod.snd he)
    rfl
  · exact (disjoint_left.mp (G.band_annulus b c) (G.band_core_mem b u.property)
      (h.symm ▸ G.annulus_core_mem c v.property)).elim
  · exact (disjoint_left.mp (G.band_annulus d a) (G.band_core_mem d v.property)
      (h ▸ G.annulus_core_mem a u.property)).elim
  · obtain rfl : a = c := by
      by_contra ne
      exact disjoint_left.mp (G.disjoint_annuli ne)
        (G.annulus_core_mem a u.property) (h.symm ▸ G.annulus_core_mem c v.property)
    have he := (G.annulus a).embedding (show (u.val, (1/2 : ℝ)) ∈ Ico 0 1 ×ˢ Icc 0 1 from
      ⟨u.property,by norm_num⟩) (show (v.val, (1/2 : ℝ)) ∈ Ico 0 1 ×ˢ Icc 0 1 from
      ⟨v.property,by norm_num⟩) h
    obtain rfl : u = v := Subtype.ext (congrArg Prod.fst he)
    rfl

end Turaev94.RibbonGraphs.RibbonSurface

namespace Turaev94.RibbonGraphs
open Set Filter CategoryTheory
open scoped Topology

/-- Select the datum at the lower or upper boundary plane. -/
private def Base.select {α : Type*} (e : Base) (lower upper : α) : α :=
  match e with
  | .bottom => lower
  | .top => upper

namespace RibbonSurface
variable {k l : ℕ} (G : RibbonSurface k l)

/-- The free port in slot `i` on the indicated plane. -/
private def freePort (side : Base) : Fin (side.select k l) → Port k l G.coupons G.arity :=
  match side with
  | .bottom => Port.input
  | .top => Port.output

/-- The core endpoint at a marked end of a band. -/
private noncomputable def endCorePoint (a : Fin G.bands × Base) : G.CorePoint :=
  ⟨.inl a.1, a.2.coordinate, by cases a.2 <;> norm_num [coreDomain, Base.coordinate]⟩

/-- The core endpoint in a boundary slot. -/
private noncomputable def freeCorePoint (side : Base) (i : Fin (side.select k l)) : G.CorePoint :=
  G.endCorePoint (G.ends.symm (G.freePort side i))

private theorem freeCorePoint_mem_standardInterval (side : Base) (i : Fin (side.select k l)) :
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
      have h' := G.core_height_interior (p := ⟨.inl b,u⟩) h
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
  · have hi := G.core_height_interior (p := ⟨.inr a,u⟩) trivial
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
private theorem freeCorePoint_tangent (side : Base) (i : Fin (side.select k l)) :
    let p := G.freeCorePoint side i
    (G.tangent p).2 ≠ 0 ∧ (0 < (G.tangent p).2 ↔ (G.ends.symm (G.freePort side i)).2 = side) := by
  let a := G.ends.symm (G.freePort side i)
  let f := G.heightFunction (.inl a.1)
  have port : G.ends (a.1,a.2) = G.freePort side i := G.ends.apply_symm_apply _
  have reg : deriv f a.2.coordinate ≠ 0 := by
    apply G.deriv_heightFunction_ne_zero_of_free
    cases side with
    | bottom => exact Or.inl ⟨i,port⟩
    | top => exact Or.inr ⟨i,port⟩
  have maps : MapsTo f (Icc 0 1) (Icc 0 1) := fun u hu ↦ G.in_slab _
    (G.core_mem_support ⟨.inl a.1,u,hu⟩)
  have he : f a.2.coordinate = side.coordinate := (G.freeCorePoint_mem_standardInterval side i).2.2
  dsimp only
  rw [← G.deriv_heightFunction]
  exact ⟨reg, deriv_pos_iff_end_eq a.2 side
    ((G.contDiff_projectedCore _).snd.differentiable (by decide) _) reg maps he⟩

end RibbonSurface
end Turaev94.RibbonGraphs

namespace Turaev94.RibbonGraphs
open CategoryTheory Set Filter
open scoped Topology

/-- In a positively framed flat chart, increasing base parameter goes to the right. -/
private theorem CouponFrame.Realizes.strictMonoOn_base {Q : Coupon} {F : CouponFrame}
    (flat : F.Realizes Q) (black : Q.IsBlackboard) (e : Base) :
    StrictMonoOn (fun u : ℝ ↦ (Q.param (u,e.coordinate)).1) (Icc 0 1) := by
  have ec : e.coordinate ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
  have base (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (Q.param (u,e.coordinate)).1 ∈ Icc F.left F.right ∧
      (Q.param (u,e.coordinate)).2.1 = F.depth ∧ (Q.param (u,e.coordinate)).2.2 = F.baseHeight e :=
    by
      have mem : Q.param (u,e.coordinate) ∈ Q.base e := ⟨u,hu,rfl⟩
      rw [flat.2 e] at mem
      exact mem
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    (Q.smooth.continuous.fst.comp (continuous_id.prodMk continuous_const)).continuousOn
  rw [interior_Icc]
  intro u hu
  let v := fderiv ℝ Q.param (u,e.coordinate) (1,0)
  let w := fderiv ℝ Q.param (u,e.coordinate) (0,1)
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have df := (Q.smooth.differentiable (by decide) (u,e.coordinate)).hasFDerivAt
  have along := df.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u e.coordinate))
  have dx := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u along
  change 0 < deriv (fun u ↦ (Q.param (u,e.coordinate)).1) u
  rw [show deriv (fun u ↦ (Q.param (u,e.coordinate)).1) u = v.1 from dx.deriv]
  have dz : v.2.2 = 0 := by
    apply (Z.hasFDerivAt.comp_hasDerivAt u along).unique
    apply (hasDerivAt_const u (F.baseHeight e)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy
    exact (base y hy).2.2
  let h (y : ℝ) := (Q.param (u,y)).2.2
  have dh : HasDerivAt h w.2.2 e.coordinate := Z.hasFDerivAt.comp_hasDerivAt _
    (df.comp_hasDerivAt _ ((hasDerivAt_const _ u).prodMk (hasDerivAt_id _)))
  have range (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : h y ∈ Icc F.bottom F.top := by
    have mem : Q.param (u,y) ∈ Q.support := ⟨(u,y),⟨Ioo_subset_Icc_self hu,hy⟩,rfl⟩
    rw [flat.1] at mem
    exact mem.1.2
  have he : h e.coordinate = F.baseHeight e := (base u (Ioo_subset_Icc_self hu)).2.2
  have nonneg : 0 ≤ w.2.2 := by
    have lim := hasDerivAt_iff_tendsto_slope_left_right.mp dh
    cases e with
    | bottom =>
      apply ge_of_tendsto lim.2
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with y hy
      exact (slope_nonneg_iff_of_le hy.1.le).mpr (he ▸ (range y (Ioo_subset_Icc_self hy)).1)
    | top =>
      apply ge_of_tendsto lim.1
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with y hy
      rw [slope_comm]
      exact (slope_nonneg_iff_of_le hy.2.le).mpr (he ▸ (range y (Ioo_subset_Icc_self hy)).2)
  have det := black (u,e.coordinate) ⟨Ioo_subset_Icc_self hu,ec⟩
  change 0 < v.1*w.2.2-v.2.2*w.1 at det
  rw [dz,zero_mul,sub_zero] at det
  exact pos_of_mul_pos_left det nonneg

namespace RibbonSurface
variable {k l : ℕ} (P : RibbonSurface k l)

/-- The actual endpoint attached to the indicated coupon slot. -/
private noncomputable def couponCorePoint (q : Fin P.coupons) (e : Base) (i : Fin (P.arity q e)) :=
  P.endCorePoint (P.ends.symm (.coupon q e i))

private theorem couponCorePoint_mem_attachment (q : Fin P.coupons) (e : Base) (i : Fin (P.arity q e)) :
    let p := P.couponCorePoint q e i
    ∃ u ∈ Icc (P.interval q e i).left (P.interval q e i).right,
      (P.coupon q).param (u,e.coordinate) = P.coreCurve p.1 p.2.val := by
  let a := P.ends.symm (.coupon q e i)
  have mem : P.coreCurve (P.endCorePoint a).1 (P.endCorePoint a).2 ∈ (P.band a.1).base a.2 :=
    ⟨1/2,by norm_num,rfl⟩
  rw [P.base_eq,show P.ends (a.1,a.2) = .coupon q e i from P.ends.apply_symm_apply _] at mem
  exact mem

end RibbonSurface
namespace StandardProjection
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} (D : StandardProjection G)

private theorem couponCorePoint_location (q : Fin G.surface.coupons) (e : Base) (i : Fin (G.surface.arity q e)) :
    let F := D.frame q
    let p := G.surface.couponCorePoint q e i
    (G.surface.location p).1 ∈ Ioo F.left F.right ∧ (G.surface.location p).2 = F.baseHeight e := by
  let P := G.surface
  let Q := P.coupon q
  let F := D.frame q
  let A := P.interval q e i
  obtain ⟨u,hu,eq⟩ := P.couponCorePoint_mem_attachment q e i
  have inside : u ∈ Ioo (0 : ℝ) 1 := ⟨A.left_pos.trans_le hu.1,hu.2.trans_lt A.right_lt_one⟩
  have base (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (Q.param (y,e.coordinate)).1 ∈ Icc F.left F.right ∧
      (Q.param (y,e.coordinate)).2.1 = F.depth ∧ (Q.param (y,e.coordinate)).2.2 = F.baseHeight e :=
    by
      have mem : Q.param (y,e.coordinate) ∈ (P.coupon q).base e := ⟨y,hy,rfl⟩
      rw [(D.flat q).2 e] at mem
      exact mem
  have mono := (D.flat q).strictMonoOn_base (D.coupon_blackboard q) e
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  change (P.coreCurve _ _).1 ∈ Ioo _ _ ∧ (P.coreCurve _ _).2.2 = _
  rw [← eq]
  exact ⟨⟨(base 0 h0).1.1.trans_lt (mono h0 (Ioo_subset_Icc_self inside) inside.1),
    (mono (Ioo_subset_Icc_self inside) h1 inside.2).trans_le (base 1 h1).1.2⟩,
    (base u (Ioo_subset_Icc_self inside)).2.2⟩

include D in
private theorem strictMono_couponCorePoint (q : Fin G.surface.coupons) (e : Base) :
    StrictMono fun i ↦ (G.surface.location (G.surface.couponCorePoint q e i)).1 := by
  intro i j hij
  let P := G.surface
  obtain ⟨u,hu,eu⟩ := P.couponCorePoint_mem_attachment q e i
  obtain ⟨v,hv,ev⟩ := P.couponCorePoint_mem_attachment q e j
  change (P.coreCurve _ _).1 < (P.coreCurve _ _).1
  rw [← eu,← ev]
  have mem {n y} (h : y ∈ Icc (P.interval q e n).left (P.interval q e n).right) : y ∈ Icc 0 1 :=
    ⟨(P.interval q e n).left_pos.le.trans h.1,h.2.trans (P.interval q e n).right_lt_one.le⟩
  exact (D.flat q).strictMonoOn_base (D.coupon_blackboard q) e (mem hu) (mem hv)
    ((hu.2.trans_lt (P.ordered q e i j hij)).trans_le hv.1)

private theorem exists_couponCorePoint_of_mem_rectangle (q : Fin G.surface.coupons) (p : G.surface.CorePoint)
    (hit : G.surface.location p ∈ (D.frame q).rectangle) :
    ∃ e i, G.surface.couponCorePoint q e i = p := by
  have attached := (D.coupon_contacts p q).mp hit
  obtain ⟨b | j,u⟩ := p
  · obtain ⟨e,side,i,he,port⟩ := attached
    exact ⟨side,i,(congrArg G.surface.endCorePoint (G.surface.ends.symm_apply_eq.mpr port.symm)).trans
      (congrArg (Sigma.mk _) (Subtype.ext he.symm))⟩
  · exact attached.elim

end StandardProjection
end Turaev94.RibbonGraphs
