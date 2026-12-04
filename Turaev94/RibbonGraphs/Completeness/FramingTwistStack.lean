/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Completeness.FramingTwistCurls
import Turaev94.RibbonGraphs.Completeness.CouponBelt
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Turaev94.RibbonGraphs.RealizationProofs.InverseStacks
import Turaev94.RibbonGraphs.RealizationProofs.SlicedCompRealization
import Turaev94.RibbonGraphs.CategoryLaws.VerticalDescent
import Turaev94.RibbonGraphs.CategoryProofs.StackExistence
import Turaev94.RibbonGraphs.Completeness.ColoredDeformation

/-!
# Adding the turns of two geometric helicoids

Take the difference of the two angle profiles. It vanishes on both boundary
planes and its height-dependent rotation takes the single helicoid onto the
two compressed strips. The transverse orientation and marked bases agree at
the seam. Stacking actual sliced curls then gives the signed power reading.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Twist

open CategoryTheory Set SignedColor StandardProjection RibbonWord
open scoped ContDiff

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private def half (a : ℝ) (p : ℝ × ℝ) := (p.1,a+p.2/2)

private theorem patch_halves (P L R : SmoothPatch)
    (lo : EqOn (P.param ∘ half 0) L.param unitSquare)
    (hi : EqOn (P.param ∘ half (1/2)) R.param unitSquare) :
    P.orientedSupport = L.orientedSupport ∪ R.orientedSupport := by
  have at_half (a : ℝ) (Q : SmoothPatch) (h : EqOn (P.param ∘ half a) Q.param unitSquare)
      (p : ℝ × ℝ) (hp : p ∈ unitSquare) (v : Space) :
      0 < orientedVolume (fderiv ℝ Q.param p (1,0)) (fderiv ℝ Q.param p (0,1)) v ↔
      0 < orientedVolume (fderiv ℝ P.param (half a p) (1,0)) (fderiv ℝ P.param (half a p) (0,1)) v := by
    let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2:ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have da : HasFDerivAt (half a) A p := by
      change HasFDerivAt (fun x : ℝ × ℝ ↦ (x.1, a+x.2/2)) A p
      simp only [div_eq_inv_mul]
      exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (2:ℝ)⁻¹).const_add a)
    have hx : A (1,0) = (1,0) := by simp [A]
    have hz : A (0,1) = (2:ℝ)⁻¹ • (0,1) := by ext <;> simp [A]
    have hd := ((P.smooth.differentiable (by decide) _).hasFDerivAt.comp p da)
    have ud : UniqueDiffWithinAt ℝ unitSquare p := (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
    have eq := fderivWithin_congr' (𝕜 := ℝ) h hp
    rw [hd.hasFDerivWithinAt.fderivWithin ud,fderivWithin_eq_fderiv ud (Q.smooth.differentiable (by decide) p)] at eq
    rw [← eq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hx,hz,map_smul]
    simp only [orientedVolume,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    constructor <;> intro pos <;> linarith only [pos]
  ext ⟨x,v⟩
  have take (a : ℝ) (ha : a = 0 ∨ a = 1/2) (Q : SmoothPatch) (h : EqOn (P.param ∘ half a) Q.param unitSquare)
      (mem : (x,v) ∈ Q.orientedSupport) : (x,v) ∈ P.orientedSupport := by
    obtain ⟨p,hp,hx,vol⟩ := mem
    refine ⟨half a p,⟨hp.1,?_⟩,(h hp).trans hx,(at_half a Q h p hp v).mp vol⟩
    rcases ha with rfl|rfl <;> change 0 ≤ _ + p.2/2 ∧ _ + p.2/2 ≤ 1 <;>
      constructor <;> linarith only [hp.2.1,hp.2.2]
  refine ⟨?_,fun m ↦ m.elim (take 0 (.inl rfl) L lo) (take _ (.inr rfl) R hi)⟩
  rintro ⟨⟨u,z⟩,hp,hx,vol⟩
  have lift (a : ℝ) (Q : SmoothPatch) (h : EqOn (P.param ∘ half a) Q.param unitSquare)
      (t : ℝ) (ht : t ∈ Icc 0 1) (eq : a+t/2 = z) : (x,v) ∈ Q.orientedSupport := by
    let p := (u,t)
    have mem : p ∈ unitSquare := ⟨hp.1,ht⟩
    have ep : half a p = (u,z) := Prod.ext rfl eq
    refine ⟨p,mem,(h mem).symm.trans ((congrArg P.param ep).trans hx),?_⟩
    exact (at_half a Q h p mem v).mpr (ep ▸ vol)
  by_cases h : z ≤ 1/2
  · exact .inl (lift 0 L lo (2*z) ⟨by linarith only [hp.2.1],by linarith⟩ (by ring))
  · exact .inr (lift (1/2) R hi (2*z-1) ⟨by linarith,by linarith only [hp.2.2]⟩ (by ring))

private def angleDifference (n m : ℤ) (z : ℝ) :=
  angle n (2*z) + angle m (2*z-1) - angle (n+m) z

private def additionIsotopy (n m : ℤ) : AmbientIsotopy :=
  rotationIsotopy (angleDifference n m)
    ((((smooth_angle n).comp (contDiff_const.mul contDiff_id)).add
      ((smooth_angle m).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub (smooth_angle _))
    (by norm_num [angleDifference,angle,crossingTime_bottom])
    (by simp only [angleDifference,angle,mul_one,crossingTime_top (show (3/4:ℝ) ≤ 2 by norm_num),
          crossingTime_top (show (3/4:ℝ) ≤ 2-1 by norm_num),crossingTime_top (show (3/4:ℝ) ≤ 1 by norm_num),
          Int.cast_add]; ring)

private theorem addition_chart (n m : ℤ) (u z : ℝ) :
    (additionIsotopy n m).endpoint (param (n+m) (u,z)) =
      rotate (angle n (2*z) + angle m (2*z-1)) (1+radius (u,z),0,z) := by
  have write : param (n+m) (u,z) = rotate (angle (n+m) z) (1+radius (u,z),0,z) := by
    simp [param,rotate,sine,cosine]
  change rotate (1 * angleDifference n m z) (param (n+m) (u,z)) = _
  rw [one_mul,write,rotate_rotate]
  rw [angleDifference,sub_add_cancel]

/-- A stack of arbitrary integral helicoids represents the sum of their turns.
Both signed orientations of the material through band are allowed. -/
theorem ambientIsotopic_add_stack (n m : ℤ) (a : SignedColor C)
    {K : ColoredRibbonSurface C [a] [a]}
    (S : StackedRepresentative (coloredTangle n a).val (coloredTangle m a).val K) :
    AmbientIsotopic (coloredTangle (n+m) a).val K := by
  let T : ThroughBands (Fin 1) (coloredTangle n a).val.surface (coloredTangle m a).val.surface :=
    { lower := Equiv.refl _, upper := Equiv.refl _, paired i := ⟨i,rfl,rfl⟩,
      seam _ := rfl, free i := ⟨.bottom,by rintro ⟨_,he⟩; cases he⟩ }
  let I := additionIsotopy n m
  have collar : I.Collared := by
    refine ⟨1/8,by norm_num,?_⟩
    intro p hp
    change rotate (1 * angleDifference n m p.2.2) p = p
    rw [one_mul]
    suffices angleDifference n m p.2.2 = 0 by rw [this,rotate_zero]
    rcases hp with h|h
    · simp only [angleDifference,angle,crossingTime_bottom (show 2*p.2.2 ≤ 1/4 by linarith),
        crossingTime_bottom (show 2*p.2.2-1 ≤ 1/4 by linarith),crossingTime_bottom (show p.2.2 ≤ 1/4 by linarith),
        mul_zero,add_zero,sub_zero]
    · simp only [angleDifference,angle,crossingTime_top (show 3/4 ≤ 2*p.2.2 by linarith),
        crossingTime_top (show 3/4 ≤ 2*p.2.2-1 by linarith),crossingTime_top (show 3/4 ≤ p.2.2 by linarith),
        mul_one,Int.cast_add]
      ring
  let J := (coloredTangle (n+m) a).val
  let P := ((I.mapColoredSurface J collar).surface.band (0 : Fin 1)).toSmoothPatch
  let lower := (band n (strandStart a)).toSmoothPatch
  let upper := (band m (strandStart a)).toSmoothPatch
  have lo : EqOn (P.param ∘ half 0) (lower.compress 0).param unitSquare := by
    rintro ⟨u,z⟩ hp
    change (additionIsotopy n m).endpoint (param (n+m) (u,0+z/2)) = compressHeight 0 (param n (u,z))
    rw [zero_add,addition_chart,show 2*(z/2) = z by ring]
    rw [show angle m (z-1) = 0 by simp [angle,crossingTime_bottom (show z-1 ≤ 1/4 by linarith only [hp.2.2])]]
    simp [rotate,compressHeight,param,radius,cosine,sine]
  have hi : EqOn (P.param ∘ half (1/2)) (upper.compress (1/2)).param unitSquare := by
    rintro ⟨u,z⟩ hp
    change (additionIsotopy n m).endpoint (param (n+m) (u,1/2+z/2)) = compressHeight (1/2) (param m (u,z))
    rw [addition_chart,show 2*(1/2+z/2)-1 = z by ring,
      show angle n (2*(1/2+z/2)) = n*(2*Real.pi) by
        simp only [angle,crossingTime_top (show 3/4 ≤ 2*(1/2+z/2) by linarith only [hp.2.1]),mul_one],
      add_comm, CouponBelt.rotate_add_turns]
    simp [rotate,compressHeight,param,radius,cosine,sine]
  let b := T.openComponentEquiv.trans S.bands
  have ori (i : Fin 1) : I.tangentEndpoint '' (J.surface.band i).orientedSupport =
      (K.surface.band (b i)).orientedSupport := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have mapped := (I.matching_mapColoredSurface J collar).band_surface (0 : Fin 1)
    apply mapped.trans
    apply (patch_halves P _ _ lo hi).trans
    rw [SmoothPatch.compress_orientedSupport,SmoothPatch.compress_orientedSupport]
    apply Eq.trans _ (S.band_orientation (T.openComponentEquiv 0)).symm
    exact (T.iUnion_component 0 (fun k ↦ compressTangent (stackBandData _ _ k).1 ''
      (stackBandData _ _ k).2.1.orientedSupport)).symm
  let : IsEmpty (Fin K.surface.coupons) := ⟨fun x ↦ by obtain ⟨i|i,rfl⟩ := S.coupons.surjective x <;> exact i.elim0⟩
  let : IsEmpty (Fin K.surface.annuli) := ⟨fun x ↦ by
    obtain ⟨(i|i)|j,rfl⟩ := S.annuli.surjective x
    exacts [i.elim0,i.elim0,T.not_isClosed _ j.property]⟩
  refine ⟨I, ⟨{
    bands := b
    annuli := Equiv.equivOfIsEmpty (Fin 0) _
    coupons := Equiv.equivOfIsEmpty (Fin 0) _
    band_surface := ori
    band_bases := ?_
    band_color := fun i ↦ S.band_color (T.openComponentEquiv i) (.inl (T.lower i)) rfl
    annulus_surface := fun i ↦ i.elim0
    annulus_direction := fun i ↦ i.elim0
    annulus_color := fun i ↦ i.elim0
    coupon_surface := fun i ↦ i.elim0
    coupon_bases := fun i ↦ i.elim0
    coupon_attachments := fun i ↦ i.elim0
    coupon_boundary := fun i ↦ i.elim0
    coupon_color := fun i ↦ i.elim0 }⟩⟩
  intro i
  have sup : I.endpoint '' (J.surface.band i).support = (K.surface.band (b i)).support := by
    rw [J.surface.band_support_eq_image i,K.surface.band_support_eq_image (b i),← ori i,image_image,image_image]
    rfl
  have base (e : Base) : EqOn I.endpoint id ((J.surface.band i).base e) := by
    change EqOn _ _ ((band (n+m) (strandStart a)).base e)
    rw [base_eq]
    intro x hx
    apply I.fixed 1 ⟨zero_le_one,le_rfl⟩
    cases e
    · exact Or.inl hx.2.2
    · exact Or.inr hx.2.2
  obtain ⟨E,start,bases⟩ := band_bases_of_base_subset (G := J) (H := K) (b := i) (d := b i)
    (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun e ↦ by
      rw [← sup,← (base e).image_eq_self]; exact image_mono ((J.surface.band i).base_subset_support e))
  exact ⟨E,start,fun e ↦ (base e).image_eq_self.trans (bases e)⟩

private theorem zero_isotopic_vertical (a : SignedColor C) :
    AmbientIsotopic (coloredTangle 0 a).val (verticalTangle [a]).val := by
  let I := AmbientIsotopy.refl
  have he : EqOn (I.endpoint ∘ (band 0 (strandStart a)).param)
      (verticalBand (0 : Fin 1) (strandStart a)).param unitSquare := by
    rintro ⟨u,z⟩ _
    change param 0 (u,z) = rectangleParam (0 : Fin 1) (u,z)
    simp [param,radius,cosine,sine,angle,rectangleParam_apply]
    ring
  refine ⟨I,⟨{
    bands := Equiv.refl _
    annuli := Equiv.refl _
    coupons := Equiv.refl _
    band_surface := ?_
    band_bases := ?_
    band_color := fun i ↦ ?_
    annulus_surface := fun i ↦ i.elim0
    annulus_direction := fun i ↦ i.elim0
    annulus_color := fun i ↦ i.elim0
    coupon_surface := fun i ↦ i.elim0
    coupon_bases := fun i ↦ i.elim0
    coupon_attachments := fun i ↦ i.elim0
    coupon_boundary := fun i ↦ i.elim0
    coupon_color := fun i ↦ i.elim0 }⟩⟩
  · intro i
    change Fin 1 at i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact I.image_orientedSupport (fun _ ⟨p,hp,eq⟩ ↦ eq ▸ hp.2) he
  · intro i
    change Fin 1 at i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact ⟨Equiv.refl _,rfl,fun e ↦ SmoothPatch.image_base_of_endpoint he e⟩
  · change Fin 1 at i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    rfl

/-- Every integral helicoid has the very same parametrized space core. -/
theorem coreCurve_helicoid (n : ℤ) (a : SignedColor C) (u : ℝ) :
    (coloredTangle n a).val.surface.coreCurve (.inl (0 : Fin 1)) u = (1,0,u) := by
  change param n (1/2,u) = _
  norm_num [param,radius]

/-- A single fixed-axis helicoid carrying any number of same-sign turns has
a sliced representative assembled from that many curl drawings. The reading
is equivalent to the vertical word exactly when the turn count vanishes. -/
theorem exists_sliced_helicoid_power (σ : CrossingSign) (k : ℕ) (V : C) :
    ∃ (G : ColoredRibbonSurface C [down V] [down V]) (P : StandardProjection G)
      (d : P.SlicedProjection),
      d.realization = (coloredTangle (k * Curl.turns σ) (down V)).val.isotopyClass ∧
      WordEquiv false d.readWord ((twist σ V).stackPower k) ∧
      (WordEquiv true d.readWord (.id [down V]) ↔ k = 0) := by
  obtain ⟨A⟩ := Curl.nonempty_drawing σ
  obtain ⟨a,read⟩ := A.exists_slicing V
  have one := Curl.ambientIsotopic_coloredTangle (Curl.turns σ) A.radius (down V) A.blackboard
  have build (j : ℕ) : ∃ (G : ColoredRibbonSurface C [down V] [down V]) (P : StandardProjection G)
      (d : P.SlicedProjection), AmbientIsotopic (coloredTangle (j * Curl.turns σ) (down V)).val G ∧
      WordEquiv false d.readWord ((twist σ V).stackPower j) := by
    induction j with
    | zero =>
      exact ⟨_,_,verticalSlicing [down V],by simpa using zero_isotopic_vertical (down V),.refl _⟩
    | succ j ih =>
      obtain ⟨_,_,d,iso,word⟩ := ih
      obtain ⟨K,P,e,⟨S⟩,he⟩ := a.exists_sliced_stack d
      obtain ⟨_,⟨T⟩⟩ := exists_stackedRepresentative (coloredTangle (Curl.turns σ) (down V)).val
        (coloredTangle (j * Curl.turns σ) (down V)).val
      have added := (ambientIsotopic_add_stack _ _ _ T).isotopyClass_eq.trans
        (T.ambientIsotopic_of_ambientIsotopic S one iso).isotopyClass_eq
      refine ⟨K,P,e,?_,he.trans (read.comp word)⟩
      apply (ColoredRibbonSurface.isotopyClass_eq_iff _ _).mp
      simpa only [Nat.cast_succ,add_mul,one_mul,add_comm (Curl.turns σ)] using added
  obtain ⟨G,P,d,iso,word⟩ := build k
  exact ⟨G,P,d,iso.isotopyClass_eq.symm,word,
    ⟨fun h ↦ (WordEquiv.twist_stackPower_id_iff true σ k V).mp (word.allow_coupons.symm.trans h),
    fun h ↦ word.allow_coupons.trans ((WordEquiv.twist_stackPower_id_iff true σ k V).mpr h)⟩⟩

/-- Insert opposite packets of any size. The same geometric stack of sliced
curl packets represents the vertical tangle and has its tangle word. -/
theorem exists_sliced_opposite_helicoid_powers (σ : CrossingSign) (k : ℕ) (V : C) :
    ∃ (A B K : ColoredRibbonSurface C [down V] [down V]) (P : StandardProjection K)
      (d : P.SlicedProjection), A.isotopyClass = (coloredTangle (k * Curl.turns σ) (down V)).val.isotopyClass ∧
      B.isotopyClass = (coloredTangle (-(k * Curl.turns σ)) (down V)).val.isotopyClass ∧
      Nonempty (StackedRepresentative A B K) ∧ d.realization = (verticalTangle [down V]).val.isotopyClass ∧
      WordEquiv false d.readWord (((twist σ V).stackPower k).comp ((twist σ.reverse V).stackPower k)) ∧
      WordEquiv false d.readWord (.id [down V]) := by
  obtain ⟨A,_,a,ca,wa,_⟩ := exists_sliced_helicoid_power σ k V
  obtain ⟨B,_,b,cb,wb,_⟩ := exists_sliced_helicoid_power σ.reverse k V
  obtain ⟨K,P,d,⟨S⟩,read⟩ := a.exists_sliced_stack b
  have rev : Curl.turns σ.reverse = -Curl.turns σ := by cases σ <;> rfl
  rw [rev,mul_neg] at cb
  let T := inverseStack_stacked (k * Curl.turns σ) (down V)
  have geom := S.ambientIsotopic_of_ambientIsotopic T ((A.isotopyClass_eq_iff _).mp ca) ((B.isotopyClass_eq_iff _).mp cb)
  have cancel : WordEquiv false ((twist σ V).comp (twist σ.reverse V)) (.id [down V]) := by
    cases σ
    · exact .tangle (.twistPosNeg V)
    · exact .tangle (.twistNegPos V)
  let u := twist σ V
  let v := twist σ.reverse V
  have all (j : ℕ) : WordEquiv false ((u.stackPower j).comp (v.stackPower j)) (.id [down V]) := by
    induction j with
    | zero => exact .idComp _
    | succ j ih =>
      apply ((WordEquiv.refl _).comp (WordEquiv.stackPower_succ_right false v j)).trans
      apply (WordEquiv.assoc u (u.stackPower j) _).trans
      apply ((WordEquiv.refl u).comp (WordEquiv.assoc _ _ v).symm).trans
      exact ((WordEquiv.refl u).comp ((ih.comp (.refl v)).trans (.idComp v))).trans cancel
  have words := read.trans (wa.comp wb)
  exact ⟨A,B,K,P,d,ca,cb,⟨S⟩,geom.isotopyClass_eq.trans (inverseStack_isotopyClass ..),words,words.trans (all k)⟩

end

end Turaev94.RibbonGraphs.Twist
