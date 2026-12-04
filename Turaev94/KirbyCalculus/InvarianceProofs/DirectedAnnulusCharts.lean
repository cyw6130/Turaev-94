/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionFraming

/-!
# Directed angular coordinates on a surgery annulus

A positive change of circle parameter preserves the oriented annulus. Reversing
both chart coordinates exchanges the two radial levels and retains the surface
orientation. These changes allow every pulled-back ribbon to use the exact
angular parameter of the input knot.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonGraphs KirbyCalculus Set Function Real
open scoped ContDiff

namespace KirbyCalculus.AngularReparametrization

theorem deriv_turns_pos (r : AngularReparametrization) (s : ℝ) : 0 < deriv r.turns s := by
  have h := (((r.smooth.differentiable (by simp) (2*π*s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_mul (2*π))).div_const (2*π)).deriv
  change deriv r.turns s = _ at h
  rw [h]
  simpa [mul_div_assoc,two_pi_pos.ne'] using r.regular (2*π*s)

end KirbyCalculus.AngularReparametrization

namespace RibbonGraphs.Annulus

private abbrev Plane := ℝ × ℝ
private abbrev Level := Icc (0 : ℝ) 1

private theorem shift_differential (A : Annulus) (y : Level) :
    Periodic (fun s ↦ fderiv ℝ A.param (s,y)) 1 := by
  intro s
  let v : Plane := (1,0)
  let p : Plane := (s,y)
  let S := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1
  have he : EqOn (fun x ↦ A.param (x+v)) A.param S := by
    intro x hx
    change A.param (x.1+1,x.2+0) = _
    rw [add_zero]
    exact A.periodic _ hx.2 _
  have uq := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod uniqueDiffOn_Icc_zero_one
  have hp : p ∈ S := ⟨trivial,y.property⟩
  have d := fderivWithin_congr' (𝕜 := ℝ) he hp
  have diff : DifferentiableAt ℝ (fun x ↦ A.param (x+v)) p := (A.smooth.differentiable (by simp) (p+v)).comp p (differentiableAt_id.add_const v)
  rw [fderivWithin_eq_fderiv (uq _ hp) diff,fderivWithin_eq_fderiv (uq _ hp) (A.smooth.differentiable (by simp) p),fderiv_comp_add_right] at d
  rwa [show p+v = (s+1,y.val) from Prod.ext rfl (add_zero _)] at d

private theorem immersed (A : Annulus) (s : ℝ) (y : Level) : Injective (fderiv ℝ A.param (s,y)) := by
  obtain ⟨t,ht,he⟩ := (A.shift_differential y).exists_mem_Ico₀ zero_lt_one s
  rw [show fderiv ℝ A.param (s,y) = _ from he]
  exact A.immersion _ ⟨Ico_subset_Icc_self ht,y.property⟩

private theorem eq_mod {A : Annulus} {s v y w : ℝ} (hy : y ∈ Icc 0 1) (hw : w ∈ Icc 0 1)
    (he : A.param (s,y) = A.param (v,w)) : (∃ k : ℤ, v-s = k • (1 : ℝ)) ∧ y = w := by
  let red := toIcoMod (zero_lt_one : (0 : ℝ) < 1) 0
  have left : A.param (red s,y) = A.param (s,y) := (A.periodic _ hy).sub_zsmul_eq _
  have right : A.param (red v,w) = A.param (v,w) := (A.periodic _ hw).sub_zsmul_eq _
  obtain ⟨ang,rad⟩ := Prod.mk.inj (A.embedding ⟨toIcoMod_mem_Ico' _ _,hy⟩ ⟨toIcoMod_mem_Ico' _ _,hw⟩
    (left.trans (he.trans right.symm)))
  exact ⟨(toIcoMod_eq_toIcoMod zero_lt_one).mp ang,rad⟩

private theorem eq_of_int_difference {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (k : ℤ) (hk : t-s = k • (1 : ℝ)) : s = t := by
  have eq := (toIcoMod_eq_toIcoMod (a := 0) zero_lt_one).mpr ⟨k,hk⟩
  rwa [(toIcoMod_eq_self _).mpr (by simpa using hs),(toIcoMod_eq_self _).mpr (by simpa using ht)] at eq

/-- Reparametrize the angular variable by a positive degree-one map in turns. -/
noncomputable def changeAngle (A : Annulus) (r : AngularReparametrization) : Annulus where
  param p := A.param (r.turns p.1,p.2)
  increasing := A.increasing
  smooth := A.smooth.comp ((r.contDiff_turns.comp contDiff_fst).prodMk contDiff_snd)
  periodic y hy s := by simpa only [r.turns_add_one] using A.periodic y hy (r.turns s)
  immersion p hp := by
    have d := (((r.contDiff_turns.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    have chain := ((A.smooth.differentiable (by simp) (r.turns p.1,p.2)).hasFDerivAt.comp p d).fderiv
    rw [show fderiv ℝ (fun z : Plane ↦ A.param (r.turns z.1,z.2)) p = _ from chain]
    apply (A.immersed _ ⟨p.2,hp.2⟩).comp
    intro a b eq
    obtain ⟨x,y⟩ := Prod.mk.inj eq
    exact Prod.ext (mul_right_cancel₀ (r.deriv_turns_pos p.1).ne' x) y
  embedding := by
    intro a ha b hb eq
    obtain ⟨⟨k,hk⟩,rad⟩ := eq_mod ha.2 hb.2 eq
    have per : Periodic (fun s ↦ r.turns s - s) 1 := fun s ↦ by
      change r.turns (s+1)-(s+1) = r.turns s-s
      rw [r.turns_add_one]; ring
    have shift := per.zsmul k a.1
    change r.turns (a.1+k • (1 : ℝ)) - (a.1+k • (1 : ℝ)) = r.turns a.1-a.1 at shift
    have val : r.turns (a.1+k • (1 : ℝ)) = r.turns b.1 := by linarith
    have x := (strictMono_of_deriv_pos r.deriv_turns_pos).injective val
    exact Prod.ext (eq_of_int_difference ha.1 hb.1 k (by linarith)) rad

/-- Reverse both cylinder coordinates, preserving the oriented surface and
its distinguished boundary while reversing the signs in the chart. -/
noncomputable def reverseCoordinates (A : Annulus) : Annulus where
  param p := A.param (1-p.1,1-p.2)
  increasing := !A.increasing
  smooth := A.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd))
  periodic y hy s := by
    have h := A.periodic (1-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩ (1-(s+1))
    rw [show 1-(s+1)+1 = 1-s by ring] at h
    exact h.symm
  immersion p hp := by
    have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub (1 : ℝ) |>.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub (1 : ℝ))
    have chain := ((A.smooth.differentiable (by simp) (1-p.1,1-p.2)).hasFDerivAt.comp p d).fderiv
    rw [show fderiv ℝ (fun z : Plane ↦ A.param (1-z.1,1-z.2)) p = _ from chain]
    apply (A.immersion _ ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,by linarith [hp.2.2],by linarith [hp.2.1]⟩).comp
    intro a b eq
    obtain ⟨x,y⟩ := Prod.mk.inj eq
    exact Prod.ext (neg_inj.mp x) (neg_inj.mp y)
  embedding := by
    intro a ha b hb eq
    obtain ⟨⟨k,hk⟩,rad⟩ := eq_mod (A := A) (y := 1-a.2) (w := 1-b.2)
      ⟨by linarith [ha.2.2],by linarith [ha.2.1]⟩ ⟨by linarith [hb.2.2],by linarith [hb.2.1]⟩ eq
    exact Prod.ext (eq_of_int_difference ha.1 hb.1 (-k) (by rw [neg_zsmul]; linarith)) (sub_right_inj.mp rad)

private theorem angle_cover (r : AngularReparametrization) (x : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, r.turns s = toIcoMod zero_lt_one (r.turns 0) x := by
  have z := (toIcoMod_mem_Ico zero_lt_one (r.turns 0) x)
  apply intermediate_value_Icc (zero_le_one' ℝ) r.contDiff_turns.continuous.continuousOn
  exact ⟨z.1,z.2.le.trans_eq (by simpa using (r.turns_add_one 0).symm)⟩

private theorem at_real_angle (A : Annulus) (s : ℝ) (y : Level) (v : Space) :
    0 < orientedVolume (fderiv ℝ A.param (s,y) (1,0)) (fderiv ℝ A.param (s,y) (0,1)) v →
      (A.param (s,y),v) ∈ A.orientedSupport := by
  intro pos
  let t := toIcoMod zero_lt_one 0 s
  have eq : A.param (t,y) = A.param (s,y) := (A.periodic _ y.property).sub_zsmul_eq _
  have df : fderiv ℝ A.param (t,y) = fderiv ℝ A.param (s,y) := (A.shift_differential y).sub_zsmul_eq _
  exact ⟨(t,y),⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' _ _),y.property⟩,eq,df.symm ▸ pos⟩

theorem orientedSupport_changeAngle (A : Annulus) (r : AngularReparametrization) :
    (A.changeAngle r).orientedSupport = A.orientedSupport := by
  let B := A.changeAngle r
  have volume (p : Plane) (v : Space) :
      orientedVolume (fderiv ℝ B.param p (1,0)) (fderiv ℝ B.param p (0,1)) v =
        deriv r.turns p.1 * orientedVolume (fderiv ℝ A.param (r.turns p.1,p.2) (1,0))
          (fderiv ℝ A.param (r.turns p.1,p.2) (0,1)) v := by
    have d := (((r.contDiff_turns.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    have chain := ((A.smooth.differentiable (by simp) (r.turns p.1,p.2)).hasFDerivAt.comp p d).fderiv
    rw [show fderiv ℝ B.param p = _ from chain]
    let L := fderiv ℝ A.param (r.turns p.1,p.2)
    change orientedVolume (L ((1 : ℝ) • deriv r.turns p.1,0)) (L ((0 : ℝ) • deriv r.turns p.1,1)) v = _
    rw [one_smul,zero_smul,show (deriv r.turns p.1,(0 : ℝ)) = (deriv r.turns p.1) • ((1,0) : Plane) by ext <;> simp,map_smul]
    dsimp [orientedVolume,L]
    ring
  ext ⟨x,v⟩
  constructor
  · rintro ⟨p,hp,eq,h⟩
    change B.param p = x at eq
    rw [← eq]
    exact A.at_real_angle (r.turns p.1) ⟨p.2,hp.2⟩ v
      ((mul_pos_iff_of_pos_left (r.deriv_turns_pos _)).mp ((volume p v) ▸ h))
  · rintro ⟨⟨x,y⟩,hp,rfl,h⟩
    obtain ⟨t,ht,eq⟩ := angle_cover r x
    have val : B.param (t,y) = A.param (x,y) := by
      change A.param (r.turns t,y) = _
      rw [eq]
      exact (A.periodic _ hp.2).sub_zsmul_eq _
    refine ⟨(t,y),⟨ht,hp.2⟩,val,?_⟩
    rw [volume,eq,show fderiv ℝ A.param (toIcoMod zero_lt_one (r.turns 0) x,y) = fderiv ℝ A.param (x,y) from
      (A.shift_differential ⟨y,hp.2⟩).sub_zsmul_eq _]
    exact mul_pos (r.deriv_turns_pos _) h

private theorem mirror_mem {p : Plane} (hp : p ∈ unitSquare) : (1-p.1,1-p.2) ∈ unitSquare :=
  ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,by linarith [hp.2.2],by linarith [hp.2.1]⟩

theorem orientedSupport_reverseCoordinates (A : Annulus) :
    A.reverseCoordinates.orientedSupport = A.orientedSupport := by
  let mir (p : Plane) := (1-p.1,1-p.2)
  have invol (p : Plane) : mir (mir p) = p := by ext <;> simp [mir]
  have vol (p : Plane) (v : Space) :
      orientedVolume (fderiv ℝ A.reverseCoordinates.param p (1,0)) (fderiv ℝ A.reverseCoordinates.param p (0,1)) v =
        orientedVolume (fderiv ℝ A.param (mir p) (1,0)) (fderiv ℝ A.param (mir p) (0,1)) v := by
    have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub (1 : ℝ) |>.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub (1 : ℝ))
    have chain := ((A.smooth.differentiable (by simp) (mir p)).hasFDerivAt.comp p d).fderiv
    rw [show fderiv ℝ A.reverseCoordinates.param p = _ from chain]
    let L := fderiv ℝ A.param (mir p)
    change orientedVolume (L (-((1,0) : Plane))) (L (-((0,1) : Plane))) v = _
    rw [map_neg,map_neg]
    simp [orientedVolume,L]
    ring
  ext ⟨x,v⟩
  constructor
  · rintro ⟨p,hp,eq,h⟩
    exact ⟨mir p,mirror_mem hp,eq,(vol p v) ▸ h⟩
  · rintro ⟨p,hp,rfl,h⟩
    exact ⟨mir p,mirror_mem hp,congrArg A.param (invol p),by rw [vol,invol]; exact h⟩

theorem base_changeAngle (A : Annulus) (r : AngularReparametrization) (e : Base) :
    (A.changeAngle r).base e = A.base e := by
  have level : e.coordinate ∈ Icc (0 : ℝ) 1 := by cases e <;> norm_num [Base.coordinate]
  ext x
  constructor
  · rintro ⟨s,_,rfl⟩
    obtain ⟨t,ht,eq⟩ := (A.periodic _ level).exists_mem_Ico₀ zero_lt_one (r.turns s)
    exact ⟨t,Ico_subset_Icc_self ht,eq.symm⟩
  · rintro ⟨s,_,rfl⟩
    obtain ⟨t,ht,eq⟩ := angle_cover r s
    exact ⟨t,ht,by change A.param (r.turns t,e.coordinate) = _; rw [eq]; exact (A.periodic _ level).sub_zsmul_eq _⟩

theorem directedBoundary_reverseCoordinates (A : Annulus) :
    A.reverseCoordinates.directedBoundary = A.directedBoundary := by
  have mirror {x : ℝ} (hx : x ∈ Icc 0 1) : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  cases h : A.increasing <;> ext x <;>
    simp only [directedBoundary,reverseCoordinates,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,SmoothPatch.base,Base.coordinate,sub_zero,sub_self,mem_image] <;>
    constructor <;> rintro ⟨u,hu,rfl⟩ <;> exact ⟨1-u,mirror hu,by simp⟩

end RibbonGraphs.Annulus

namespace KirbyCalculus.ColoredSurgeryProjection

variable {C : Type*} [Category* C] [MonoidalCategory C]
  [RigidCategory C] {m : ℕ} {P : SurgeryPair C m} {color : Fin m → C}
  (p : ColoredSurgeryProjection P color)

/-- The ribbon of a designated component pulled back with its core direction
and angular parameter aligned to the original link. -/
noncomputable def pulledBackAnnulus (i : Fin m) : Annulus :=
  let A := p.whole.surface.annulus (p.pieces.annuli (.inr i))
  p.ambient.symm.mapAnnulus ((if A.increasing then A else A.reverseCoordinates).changeAngle (p.reparam i))

/-- Radial parallels in the aligned chart are the transported diagram
parallels, in reversed radial order when the diagram chart is decreasing. -/
theorem parallelCurve_pulledBackAnnulus (i : Fin m) (y : Icc (0 : ℝ) 1) :
    (p.pulledBackAnnulus i).parallelCurve y = p.pulledBackParallel i
      (if (p.whole.surface.annulus (p.pieces.annuli (.inr i))).increasing then y
       else ⟨1-y.val,by exact ⟨by linarith [y.property.2],by linarith [y.property.1]⟩⟩) := by
  apply PeriodicSpaceCurve.ext
  funext s
  cases h : (p.whole.surface.annulus (p.pieces.annuli (.inr i))).increasing <;>
    simp only [pulledBackAnnulus,pulledBackParallel,h,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem pulledBackAnnulus_core (i : Fin m) (s : ℝ) :
    (p.pulledBackAnnulus i).param (s,1/2) = P.link.curve i (2*π*s) := by
  let y : Icc (0 : ℝ) 1 := ⟨1/2,by norm_num⟩
  change ((p.pulledBackAnnulus i).parallelCurve y).point s = _
  rw [p.parallelCurve_pulledBackAnnulus]
  convert p.pulledBackParallel_middle i s using 2
  split <;> apply congrArg (p.pulledBackParallel i) <;> apply Subtype.ext <;> norm_num [y]

end KirbyCalculus.ColoredSurgeryProjection

end Turaev94
