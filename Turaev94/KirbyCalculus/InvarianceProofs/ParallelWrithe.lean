/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ParallelCrossings
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Covering.AddCircle

/-!
# Crossings away from the diagonal in a thin parallel diagram

Track each old self-overcrossing on the torus of angular parameters. The
implicit function theorem continues each transverse pair, with its sign.
Compactness excludes additional off-diagonal crossings when the projected
parallel has locally unique angular coordinates near the core.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open RibbonGraphs Function Set Real Filter Topology
open scoped ContDiff

noncomputable section

private abbrev Plane := ℝ × ℝ
private abbrev Torus := Real.Angle × Real.Angle

/-- A smooth family of closed curves in radians, with the given central curve. -/
structure PeriodicParallel (c : ℝ → Space) where
  point : ℝ × ℝ → Space
  smooth : ContDiff ℝ ∞ point
  periodic : ∀ d, Periodic (fun s ↦ point (d,s)) (2*π)
  central : ∀ s, point (0,s) = c s

namespace PeriodicParallel

theorem periodic_projected_tangent {c : ℝ → Space} (h : Periodic c (2*π)) :
    Periodic (deriv (picture ∘ c)) (2*π) := fun t ↦ by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f : ℝ → ℝ × ℝ ↦ deriv f t) (funext fun u ↦ congrArg picture (h u))

variable {c : ℝ → Space} (P : PeriodicParallel c) (period : Periodic c (2*π))

/-- The pairs where the core passes over the specified member of the family. -/
def overcrossings (d : ℝ) : Set (Real.Angle × Real.Angle) :=
  {x | let a := period.lift x.1
       let b := (P.periodic d).lift x.2
       picture a = picture b ∧ a.2.1 < b.2.1}

/-- Overpass-first projected tangent determinant in the family. -/
def crossingArea (d : ℝ) (x : Real.Angle × Real.Angle) : ℝ :=
  pictureArea ((periodic_projected_tangent period).lift x.1)
    ((periodic_projected_tangent (P.periodic d)).lift x.2)

/-- Local sign test used by the crossing sum on a transverse pair. -/
def crossingSign (d : ℝ) (x : Real.Angle × Real.Angle) : ℤ :=
  if 0 < P.crossingArea period d x then 1 else -1

end PeriodicParallel

private def angles (w : Plane) : Torus := ((w.1 : Real.Angle),(w.2 : Real.Angle))

private theorem continuous_angles : Continuous angles :=
  ((AddCircle.continuous_mk' _).comp continuous_fst).prodMk ((AddCircle.continuous_mk' _).comp continuous_snd)

private theorem eventually_angles {w : Plane} {P : ℝ × Torus → Prop}
    (h : ∀ᶠ z : ℝ × Plane in 𝓝 (0,w), P (z.1,angles z.2)) :
    ∀ᶠ z in 𝓝 (0,angles w), P z := by
  let f : ℝ × Plane → ℝ × Torus := Prod.map id angles
  have ho := (AddCircle.isLocalHomeomorph_coe (2*π)).isOpenMap
  have open_f : IsOpenMap f := IsOpenMap.id.prodMap (ho.prodMap ho)
  have cont : Continuous f := continuous_id.prodMap continuous_angles
  exact open_f.map_nhds_eq (cont.continuousAt (x := (0,w))) ▸ (show ∀ᶠ z in map f (𝓝 (0,w)), P z from h)

private instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

private noncomputable def rep (a : Real.Angle) : Ico (0 : ℝ) (2*π) :=
  ⟨(AddCircle.equivIco (2*π) 0 a).val,by simpa using (AddCircle.equivIco (2*π) 0 a).property⟩

private theorem angle_rep (a : Real.Angle) : ((rep a).val : Real.Angle) = a :=
  AddCircle.coe_equivIco

private def representatives (a : Torus) : Plane := ((rep a.1).val,(rep a.2).val)

private theorem angles_representatives (a : Torus) : angles (representatives a) = a :=
  Prod.ext (angle_rep _) (angle_rep _)

namespace FramedLinkDiagram

variable {m : ℕ} (L : FramedLinkDiagram m) (i : Fin m) (P : PeriodicParallel (L.curve i))

private def coreTangent (θ : ℝ) : Plane := deriv (picture ∘ L.curve i) θ

private theorem coreTangent_eq (θ : ℝ) :
    L.coreTangent i θ = ((deriv (L.plane i) θ).re, (deriv (L.plane i) θ).im) := by
  have d := ((L.smooth_plane i).differentiable (by simp) θ).hasDerivAt
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ d).prodMk
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ d)).deriv

private theorem over_angles (d : ℝ) (w : Plane) :
    angles w ∈ P.overcrossings (L.periodic_curve i) d ↔
      picture (L.curve i w.1) = picture (P.point (d,w.2)) ∧
        (L.curve i w.1).2.1 < (P.point (d,w.2)).2.1 := Iff.rfl

private theorem sign_angles (d : ℝ) (w : Plane) :
    P.crossingSign (L.periodic_curve i) d (angles w) =
      if 0 < pictureArea (L.coreTangent i w.1) (deriv (picture ∘ (fun t ↦ P.point (d,t))) w.2)
      then 1 else -1 := rfl

private theorem over_zero (w : Plane) :
    angles w ∈ P.overcrossings (L.periodic_curve i) 0 ↔
      L.plane i w.1 = L.plane i w.2 ∧ L.depth i w.2 < L.depth i w.1 := by
  simp only [over_angles,P.central,LinkProjection.curve,
    picture,Prod.mk.injEq,neg_lt_neg_iff,Complex.ext_iff]

private theorem zero_tangent (t : ℝ) :
    deriv (picture ∘ (fun t ↦ P.point (0,t))) t = L.coreTangent i t := by
  simp only [Function.comp_def,P.central,coreTangent]

private theorem exists_old_crossings :
    ∃ S : Finset Torus, (∀ a, a ∈ S ↔ a ∈ P.overcrossings (L.periodic_curve i) 0) ∧
      ∑ a ∈ S, P.crossingSign (L.periodic_curve i) 0 a = L.writhe i := by
  classical
  let old := L.finite_crossings.toFinset.filter fun p ↦ p.1.1 = i ∧ p.2.1 = i
  let pair (p : LinkParameter m × LinkParameter m) : Torus :=
    angles (p.1.2.val,p.2.2.val)
  have mem p : p ∈ old ↔ p ∈ L.crossings ∧ p.1.1 = i ∧ p.2.1 = i := by simp [old]
  have ang_inj {u v : Ico (0 : ℝ) (2*π)} (h : (u.val : Real.Angle) = v.val) : u = v :=
    Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simp) (by simp)).mp h)
  have inj : InjOn pair old := by
    intro p hp q hq he
    have hp' := (mem p).mp hp
    have hq' := (mem q).mp hq
    exact Prod.ext (Prod.ext (hp'.2.1.trans hq'.2.1.symm) (ang_inj (congrArg Prod.fst he)))
      (Prod.ext (hp'.2.2.trans hq'.2.2.symm) (ang_inj (congrArg Prod.snd he)))
  refine ⟨old.image pair,fun a ↦ ?_,?_⟩
  · constructor
    · intro h
      obtain ⟨⟨⟨j,u⟩,l,v⟩,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨he,hj,hl⟩ := (mem _).mp hp
      change j = i at hj
      change l = i at hl
      subst j l
      exact (L.over_zero i P (u.val,v.val)).mpr he
    · intro h
      let u := rep a.1
      let v := rep a.2
      have ha : angles (u.val,v.val) = a := angles_representatives a
      exact Finset.mem_image.mpr ⟨((i,u),(i,v)),(mem _).mpr
        ⟨(L.over_zero i P (u.val,v.val)).mp (ha ▸ h),rfl,rfl⟩,ha⟩
  · rw [Finset.sum_image inj, writhe, overcrossingSum, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨⟨j,u⟩,l,v⟩ hp
    obtain ⟨_,hj,hl⟩ := (mem _).mp hp
    change j = i at hj
    change l = i at hl
    subst j l
    simp only [pair,sign_angles,zero_tangent,coreTangent_eq,pictureArea,LinkProjection.tangentDet]
    rfl

private theorem continuation (a : Torus) (ha : a ∈ P.overcrossings (L.periodic_curve i) 0) :
    ∃ b : ℝ → Torus, Tendsto b (𝓝 0) (𝓝 a) ∧
      (∀ᶠ d in 𝓝 0, b d ∈ P.overcrossings (L.periodic_curve i) d ∧ (b d).1 ≠ (b d).2 ∧
        P.crossingArea (L.periodic_curve i) d (b d) ≠ 0 ∧
        P.crossingSign (L.periodic_curve i) d (b d) = P.crossingSign (L.periodic_curve i) 0 a) ∧
      ∀ᶠ z : ℝ × Torus in 𝓝 (0,a), z.2 ∈ P.overcrossings (L.periodic_curve i) z.1 → b z.1 = z.2 := by
  let w := representatives a
  have aw : angles w = a := angles_representatives a
  have hraw := (L.over_zero i P w).mp (aw ▸ ha)
  have hcross : ((i,rep a.1),(i,rep a.2)) ∈ L.crossings := hraw
  have nd : a.1 ≠ a.2 := fun e ↦ by
    have he := congrArg (fun t ↦ L.depth i (rep t).val) e
    exact (hraw.2.not_ge he.le)
  let c := picture ∘ L.curve i
  let g (z : Plane) := picture (P.point (z.1,z.2))
  have smoothPic : ContDiff ℝ ∞ picture := contDiff_fst.prodMk contDiff_snd.snd
  have hc : ContDiff ℝ ∞ c := smoothPic.comp (L.contDiff_curve i)
  have hg : ContDiff ℝ ∞ g := smoothPic.comp (P.smooth)
  have gz : (fun t ↦ g (0,t)) = c := by
    funext t
    simp [g,c,P.central]
  have he : c w.1 = g (0,w.2) := ((L.over_angles i P 0 w).mp (aw ▸ ha)).1
  have area : pictureArea (deriv c w.1) (deriv (fun s ↦ g (0,s)) w.2) ≠ 0 := by
    rw [gz]
    change pictureArea (L.coreTangent i w.1) (L.coreTangent i w.2) ≠ 0
    rw [coreTangent_eq,coreTangent_eq]
    exact L.transverse _ hcross
  obtain ⟨branch,lim,root,unique⟩ := exists_crossing_continuation c g hc hg w.1 w.2 he area
  have tend : Tendsto (fun d ↦ (d,branch d)) (𝓝 0) (𝓝 (0,w)) := tendsto_id.prodMk_nhds lim
  have lim' : Tendsto (angles ∘ branch) (𝓝 0) (𝓝 a) :=
    aw ▸ continuous_angles.continuousAt.tendsto.comp lim
  refine ⟨angles ∘ branch,lim',?_,?_⟩
  · have neq : ∀ᶠ d in 𝓝 0, (angles (branch d)).1 ≠ (angles (branch d)).2 :=
      lim' (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds nd)
    let dep₁ (z : ℝ × Plane) := (L.curve i z.2.1).2.1
    let dep₂ (z : ℝ × Plane) := (P.point (z.1,z.2.2)).2.1
    have h₁ : Continuous dep₁ := ((L.contDiff_curve i).continuous.comp continuous_snd.fst).snd.fst
    have h₂ : Continuous dep₂ :=
      ((P.smooth).continuous.comp (continuous_fst.prodMk continuous_snd.snd)).snd.fst
    have over := tend ((isOpen_lt h₁ h₂).mem_nhds ((L.over_angles i P 0 w).mp (aw ▸ ha)).2)
    let det (z : ℝ × Plane) := pictureArea (deriv c z.2.1)
      (fderiv ℝ g (z.1,z.2.2) (0,1))
    have dt (d s : ℝ) : deriv (fun t ↦ g (d,t)) s = fderiv ℝ g (d,s) (0,1) := by
      exact (((hg.differentiable (by simp) (d,s)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s d).prodMk (hasDerivAt_id s))).deriv
    have cont : Continuous det := by
      have h₃ : Continuous (fun z : ℝ × Plane ↦ deriv c z.2.1) := (contDiff_infty_iff_deriv.mp hc).2.continuous.comp continuous_snd.fst
      have h₄ : Continuous (fun z : ℝ × Plane ↦ fderiv ℝ g (z.1,z.2.2) (0,1)) := ((hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0,1) : Plane)))).comp
        (continuous_fst.prodMk continuous_snd.snd)
      exact (h₃.fst.mul h₄.snd).sub (h₃.snd.mul h₄.fst)
    have hd : det (0,w) ≠ 0 := by simpa only [det,← dt] using area
    have same : ∀ᶠ z in 𝓝 ((0 : ℝ),w), (0 < det z ↔ 0 < det (0,w)) := by
      rcases hd.lt_or_gt with h | h
      · filter_upwards [(isOpen_lt cont continuous_const).mem_nhds h] with z hz
        exact iff_of_false (not_lt.mpr (le_of_lt hz)) (not_lt.mpr h.le)
      · filter_upwards [(isOpen_lt continuous_const cont).mem_nhds h] with z hz
        exact iff_of_true hz h
    have regular : ∀ᶠ z in 𝓝 ((0 : ℝ),w), det z ≠ 0 := (isOpen_ne_fun cont continuous_const).mem_nhds hd
    filter_upwards [root,over,neq,tend same,tend regular] with d hr ho hn hs hreg
    refine ⟨(L.over_angles i P d _).mpr ⟨hr,ho⟩,hn,?_,?_⟩
    · change pictureArea (deriv c _) (deriv (fun s ↦ g (d,s)) _) ≠ 0
      rw [dt]
      exact hreg
    · rw [← aw,Function.comp_apply,sign_angles,sign_angles]
      change (if 0 < pictureArea (deriv c _) (deriv (fun s ↦ g (d,s)) _) then _ else _) =
        (if 0 < pictureArea (deriv c _) (deriv (fun s ↦ g (0,s)) _) then _ else _)
      simp only [dt]
      by_cases h : 0 < det (0,w)
      · exact (ite_eq_left (hs.mpr h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (h ∘ hs.mp)).trans (ite_eq_right h).symm
  · rw [← aw]
    apply eventually_angles
    filter_upwards [unique] with z hz h
    exact congrArg angles (hz.mp ((L.over_angles i P z.1 _).mp h).1)

private theorem outside_old
    (diagChart : ∀ t ∈ Ico (0 : ℝ) (2*π), ∀ᶠ z : ℝ × Plane in 𝓝 (0,t,t),
      picture (L.curve i z.2.1) = picture (P.point (z.1,z.2.2)) → z.2.1 = z.2.2) (a : Torus) (ha : a ∉ P.overcrossings (L.periodic_curve i) 0) :
    ∀ᶠ z : ℝ × Torus in 𝓝 (0,a), z.2 ∈ P.overcrossings (L.periodic_curve i) z.1 → z.2.1 = z.2.2 := by
  by_cases diag : a.1 = a.2
  · rcases a with ⟨a,b⟩
    change a = b at diag
    subst b
    let t := rep a
    have he : angles (t.val,t.val) = (a,a) := Prod.ext (angle_rep a) (angle_rep a)
    rw [← he]
    apply eventually_angles (w := (t.val,t.val))
    filter_upwards [diagChart t t.property] with z hz he
    exact congrArg (fun u : ℝ ↦ (u : Real.Angle)) (hz ((L.over_angles i P _ _).mp he).1)
  let w := representatives a
  rw [← angles_representatives a]
  apply eventually_angles
  have not_over := (L.over_zero i P w).not.mp (fun h ↦ ha (angles_representatives a ▸ h))
  let p (z : ℝ × Plane) := L.curve i z.2.1
  let q (z : ℝ × Plane) := P.point (z.1,z.2.2)
  have hp : Continuous p := (L.contDiff_curve i).continuous.comp continuous_snd.fst
  have hq : Continuous q := (P.smooth).continuous.comp (continuous_fst.prodMk continuous_snd.snd)
  have q₀ : q (0,w) = L.curve i w.2 := by simp [q,P.central]
  by_cases same : L.plane i w.1 = L.plane i w.2
  · have lt : L.depth i w.1 < L.depth i w.2 := by
      apply lt_of_le_of_ne (le_of_not_gt fun h ↦ not_over ⟨same,h⟩)
      intro eq
      have h : L.lifted (i,rep a.1) = L.lifted (i,rep a.2) := by
        change ((L.plane i w.1).re,-L.depth i w.1,(L.plane i w.1).im) = _
        rw [same,eq]
        rfl
      have hrep := congrArg (fun z : LinkParameter m ↦ (z.2.val : Real.Angle)) (L.embedded h)
      exact diag ((angle_rep a.1).symm.trans (hrep.trans (angle_rep a.2)))
    have ho : (q (0,w)).2.1 < (p (0,w)).2.1 := by rw [q₀]; exact neg_lt_neg lt
    filter_upwards [(isOpen_lt hq.snd.fst hp.snd.fst).mem_nhds ho] with z hz he
    exact (hz.asymm ((L.over_angles i P _ _).mp he).2).elim
  · have ne : picture (p (0,w)) ≠ picture (q (0,w)) := by
      rw [q₀]
      exact fun e ↦ same (Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
    have openNe := isOpen_ne_fun (hp.fst.prodMk hp.snd.snd) (hq.fst.prodMk hq.snd.snd)
    filter_upwards [openNe.mem_nhds ne] with z hz he
    exact (hz ((L.over_angles i P _ _).mp he).1).elim

/-- Away from equal angular parameters, a sufficiently thin parallel has the
same signed crossing count as the core diagram. -/
theorem eventually_parallel_offDiagonal_sum
    (diagChart : ∀ t ∈ Ico (0 : ℝ) (2*π), ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0,t,t),
      picture (L.curve i z.2.1) = picture (P.point (z.1,z.2.2)) → z.2.1 = z.2.2) :
    ∀ᶠ d in 𝓝 (0 : ℝ), ∃ S : Finset (Real.Angle × Real.Angle),
      (∀ a, a ∈ S ↔ a ∈ P.overcrossings (L.periodic_curve i) d ∧ a.1 ≠ a.2) ∧
      (∀ a ∈ S, P.crossingArea (L.periodic_curve i) d a ≠ 0) ∧
      ∑ a ∈ S, P.crossingSign (L.periodic_curve i) d a = L.writhe i := by
  classical
  let : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))
  obtain ⟨O,old,sum⟩ := L.exists_old_crossings i P
  choose b lim yes unique using fun a : O ↦ L.continuation i P a.val ((old _).mp a.property)
  have complete : ∀ᶠ d in 𝓝 0, ∀ a : Torus, a ∈ P.overcrossings (L.periodic_curve i) d →
      a.1 = a.2 ∨ ∃ j : O, b j d = a := by
    apply (isCompact_univ.eventually_forall_of_forall_eventually ?_).mono
      (fun _ h a ↦ h a (mem_univ a))
    intro a _
    by_cases h : a ∈ O
    · let j : O := ⟨a,h⟩
      filter_upwards [unique j] with z hz he
      exact Or.inr ⟨j,hz he⟩
    · filter_upwards [L.outside_old i P diagChart a ((old a).not.mp h)] with z hz he
      exact Or.inl (hz he)
  have sep : ∀ᶠ d in 𝓝 0, ∀ x y : O, x ≠ y → b x d ≠ b y d := by
    apply eventually_all.mpr fun x ↦ eventually_all.mpr fun y ↦ ?_
    by_cases e : x = y
    · exact .of_forall fun _ ne ↦ (ne e).elim
    · have ne : x.val ≠ y.val := fun h ↦ e (Subtype.ext h)
      have apart : ∀ᶠ d in 𝓝 0, b x d ≠ b y d :=
        (lim x).prodMk_nhds (lim y) ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ne)
      exact apart.mono fun _ h _ ↦ h
  filter_upwards [complete,sep,eventually_all.mpr yes] with d all apart valid
  let emb : O ↪ Torus := ⟨fun x ↦ b x d,fun {x y} eq ↦ by_contra fun ne ↦ apart x y ne eq⟩
  refine ⟨Finset.univ.map emb,fun a ↦ ?_,?_,?_⟩
  · simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨(valid j).1,(valid j).2.1⟩
    · rintro ⟨ha,ne⟩
      exact (all a ha).resolve_left ne
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ha
    exact (valid j).2.2.1
  · rw [Finset.sum_map, ← sum, ← Finset.sum_attach O (P.crossingSign (L.periodic_curve i) 0), Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro j _
    exact (valid j).2.2.2

end FramedLinkDiagram
end
end Turaev94.KirbyCalculus
