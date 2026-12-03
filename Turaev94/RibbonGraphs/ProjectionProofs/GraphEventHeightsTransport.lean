/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.HeightShiftProjection
import Turaev94.RibbonGraphs.ProjectionProofs.CoreEmbedding
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Transporting a diagram under an increasing change of picture height

An increasing change of height preserves a positive picture Jacobian and
transverse crossings. If each vertical fiber of a frame is mapped onto the
same height interval, the transported coupon again realizes an exact frame.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open CategoryTheory Function Set
open scoped ContDiff

/-- The frame obtained by applying an increasing height coordinate to both bases. -/
def CouponFrame.mapHeight (F : CouponFrame) (g : ℝ → ℝ) (inc : StrictMono g) : CouponFrame :=
  { F with bottom := g F.bottom, top := g F.top, height_pos := inc F.height_pos }

private theorem image_frame {h : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (F : CouponFrame) (inc : StrictMono g)
    (ct : Continuous g) (eq : ∀ p ∈ F.rectangle, h p.1 p.2 = g p.2) :
    (fun p : ℝ × ℝ ↦ (p.1,h p.1 p.2)) '' F.rectangle = (F.mapHeight g inc).rectangle := by
  ext p
  constructor
  · rintro ⟨b,hb,rfl⟩
    refine ⟨hb.1,?_⟩
    change h b.1 b.2 ∈ Icc _ _
    rw [eq b hb]
    exact ⟨inc.monotone hb.2.1,inc.monotone hb.2.2⟩
  · intro hp
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc F.height_pos.le ct.continuousOn hp.2
    exact ⟨(p.1,v),⟨hp.1,hv⟩,Prod.ext rfl ((eq (p.1,v) ⟨hp.1,hv⟩).trans he)⟩

private theorem flat_vertical {Q : Coupon} {F : CouponFrame} (flat : F.Realizes Q)
    (I : AmbientIsotopy) (sl : Q.support ⊆ slab) {h : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (endpoint : ∀ p : Space, I.endpoint p = (p.1,p.2.1,h p.1 p.2.2))
    (inc : StrictMono g) (ct : Continuous g) (eq : ∀ p ∈ F.rectangle, h p.1 p.2 = g p.2) :
    (Q.toSmoothPatch.moved I sl).support = {p | picture p ∈ (F.mapHeight g inc).rectangle ∧ p.2.1 = F.depth} ∧
      ∀ e, (Q.toSmoothPatch.moved I sl).base e = {p | p.1 ∈ Icc F.left F.right ∧ p.2.1 = F.depth ∧
        p.2.2 = (F.mapHeight g inc).baseHeight e} := by
  constructor
  · rw [Q.toSmoothPatch.moved_support,flat.1,← image_frame F inc ct eq]
    ext p
    constructor
    · rintro ⟨a,⟨ha,hy⟩,rfl⟩
      rw [endpoint]; exact ⟨⟨picture a,ha,rfl⟩,hy⟩
    · rintro ⟨⟨v,hv,he⟩,hy⟩
      refine ⟨(v.1,F.depth,v.2),⟨hv,rfl⟩,?_⟩
      rw [endpoint]
      have hx : v.1 = p.1 := congrArg Prod.fst he
      have hz : h v.1 v.2 = p.2.2 := congrArg Prod.snd he
      exact Prod.ext hx (Prod.ext hy.symm hz)
  · intro e
    rw [Q.toSmoothPatch.moved_base,flat.2 e]
    have hz : F.baseHeight e ∈ Icc F.bottom F.top := by
      cases e <;> exact ⟨by first | rfl | exact F.height_pos.le,by first | rfl | exact F.height_pos.le⟩
    have baseEq : (F.mapHeight g inc).baseHeight e = g (F.baseHeight e) := by cases e <;> rfl
    ext p
    constructor
    · rintro ⟨a,⟨hx,hy,az⟩,rfl⟩
      rw [endpoint]; exact ⟨hx,hy,(eq (picture a) ⟨hx,az ▸ hz⟩).trans ((congrArg g az).trans baseEq.symm)⟩
    · rintro ⟨hx,hy,hz'⟩
      refine ⟨(p.1,p.2.1,F.baseHeight e),⟨hx,hy,rfl⟩,?_⟩
      rw [endpoint]
      exact Prod.ext rfl (Prod.ext rfl ((eq (p.1,F.baseHeight e) ⟨hx,hz⟩).trans (baseEq.symm.trans hz'.symm)))

namespace RibbonSurface

/-- The moved projected curve is the image of the original parametrized curve at every real lift. -/
theorem moved_projectedCore_vertical {k l : ℕ} (P : RibbonSurface k l) (I : AmbientIsotopy)
    (fix : I.FixesCollars) {h : ℝ → ℝ → ℝ} (endp : ∀ p : Space, I.endpoint p = (p.1,p.2.1,h p.1 p.2.2))
    (r : P.Strand) (u : ℝ) : (P.moved I fix).projectedCore r u =
      ((P.projectedCore r u).1,h (P.projectedCore r u).1 (P.projectedCore r u).2) := by
  change picture ((P.moved I fix).coreCurve r u) = _
  rw [P.moved_coreCurve,comp_apply,endp]
  rfl

end RibbonSurface

namespace StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t}

/-- Any smooth vertically increasing picture change that takes the bases of
each coupon to constant heights transports the entire standard projection. -/
theorem exists_movedVerticalProjection (D : StandardProjection G) (I : AmbientIsotopy) (fix : I.FixesCollars)
    (h : ℝ → ℝ → ℝ) (sm : ContDiff ℝ ∞ (uncurry h)) (pos : ∀ x z, 0 < deriv (h x) z)
    (endp : ∀ p : Space, I.endpoint p = (p.1,p.2.1,h p.1 p.2.2))
    (g : Fin G.surface.coupons → ℝ → ℝ) (inc : ∀ q, StrictMono (g q)) (ct : ∀ q, Continuous (g q))
    (onFrame : ∀ q, ∀ p ∈ (D.frame q).rectangle, h p.1 p.2 = g q p.2) :
    ∃ E : StandardProjection (G.moved I fix), (E.frame = fun q ↦ (D.frame q).mapHeight (g q) (inc q)) ∧
      ∀ p q, let e := G.surface.movedCorePoints I fix
        (G.moved I fix).surface.Overcrossing (e p) (e q) ↔ G.surface.Overcrossing p q := by
  let P := G.surface
  let H := G.moved I fix
  let e := P.movedCorePoints I fix
  let m (v : ℝ × ℝ) := (v.1,h v.1 v.2)
  have ms : ContDiff ℝ ∞ m := contDiff_fst.prodMk sm
  have inj : Injective m := by
    rintro ⟨x,z⟩ ⟨y,w⟩ he
    obtain rfl : x = y := congrArg Prod.fst he
    exact Prod.ext rfl ((strictMono_of_deriv_pos (pos x)).injective (congrArg Prod.snd he))
  have loc (p : P.CorePoint) : H.surface.location (e p) = m (P.location p) := by
    obtain ⟨b | j,u⟩ := p <;> exact P.moved_projectedCore_vertical I fix endp _ _
  have depth (p : P.CorePoint) : H.surface.depthCoord (e p) = P.depthCoord p := by
    have hd (x : Space) : (I.endpoint x).2.1 = x.2.1 := by rw [endp]
    obtain ⟨b | j,u⟩ := p
    · exact hd (P.coreCurve (.inl b) u.val)
    · exact hd (P.coreCurve (.inr j) u.val)
  have cross (p q : P.CorePoint) : H.surface.Overcrossing (e p) (e q) ↔ P.Overcrossing p q := by
    simp only [RibbonSurface.Overcrossing,loc,depth,inj.eq_iff]
  have normal (x : Space) : fderiv ℝ I.endpoint x (0,-1,0) = (0,-1,0) := by
    let c (u : ℝ) : Space := (x.1,x.2.1-u,x.2.2)
    have dc : HasDerivAt c (0,-1,0) 0 := by
      convert! (hasDerivAt_const 0 x.1).prodMk (((hasDerivAt_const 0 x.2.1).sub (hasDerivAt_id 0)).prodMk
        (hasDerivAt_const 0 x.2.2)) using 1
      simp
    have at0 : c 0 = x := by simp [c]
    have eq : I.endpoint ∘ c = fun u ↦ (x.1,x.2.1-u,h x.1 x.2.2) := funext fun u ↦ endp (c u)
    have d := (I.differentiable_endpoint (c 0)).hasFDerivAt.comp_hasDerivAt 0 dc
    rw [at0,eq] at d
    have d' := (hasDerivAt_const 0 x.1).prodMk (((hasDerivAt_const 0 x.2.1).sub (hasDerivAt_id 0)).prodMk
      (hasDerivAt_const 0 (h x.1 x.2.2)))
    simpa using d.unique d'
  have black (Q : SmoothPatch) (sl : Q.support ⊆ slab) (hb : Q.IsBlackboard) : (Q.moved I sl).IsBlackboard := by
    intro p hp
    rw [pictureArea_eq_orientedVolume,← normal (Q.param p)]
    change 0 < orientedVolume (fderiv ℝ (I.endpoint ∘ Q.param) p _) (fderiv ℝ (I.endpoint ∘ Q.param) p _) _
    rw [Q.moved_volume]
    exact mul_pos (I.jacobian_endpoint_pos (sl ⟨p,hp,rfl⟩)) (pictureArea_eq_orientedVolume .. ▸ hb p hp)
  have vel (p : P.CorePoint) : H.surface.tangent (e p) = fderiv ℝ m (P.location p) (P.tangent p) := by
    have eq : H.surface.projectedCore p.1 = m ∘ P.projectedCore p.1 :=
      funext (P.moved_projectedCore_vertical I fix endp p.1)
    have tv : H.surface.tangent (e p) = deriv (H.surface.projectedCore p.1) p.2.val := by
      obtain ⟨b | j,u⟩ := p <;> rfl
    rw [tv,eq]
    exact ((ms.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _
      ((P.contDiff_projectedCore _).differentiable (by decide) _).hasDerivAt).deriv
  have decomp (b v : ℝ × ℝ) : fderiv ℝ m b v =
      (v.1, v.1 * (fderiv ℝ (uncurry h) b (1,0)) + v.2 * deriv (h b.1) b.2) := by
    have d := (sm.differentiable (by decide) b).hasFDerivAt
    have dy : deriv (h b.1) b.2 = fderiv ℝ (uncurry h) b (0,1) :=
      ((show HasFDerivAt (uncurry h) _ (b.1,b.2) from d).comp_hasDerivAt b.2
        ((hasDerivAt_const b.2 b.1).prodMk (hasDerivAt_id b.2))).deriv
    rw [dy,show fderiv ℝ m b = _ from (hasFDerivAt_fst.prodMk d).fderiv]
    refine Prod.ext rfl ?_
    change fderiv ℝ (uncurry h) b v = _
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
    exact congrArg _ (by ext <;> simp)
  refine ⟨{
    frame := fun q ↦ (D.frame q).mapHeight (g q) (inc q)
    flat := fun q ↦ flat_vertical (D.flat q) I (P.coupon_support_subset_slab q) endp (inc q) (ct q) (onFrame q)
    disjoint_frames := fun i j hij ↦ by
      dsimp only
      rw [← image_frame _ (inc i) (ct i) (onFrame i),← image_frame _ (inc j) (ct j) (onFrame j)]
      apply disjoint_left.mpr
      rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
      exact disjoint_left.mp (D.disjoint_frames hij) hu ((inj eq) ▸ hv)
    band_blackboard := fun b ↦ black _ (P.band_support_subset_slab b) (D.band_blackboard b)
    annulus_blackboard := fun j ↦ black _ (P.annulus_support_subset_slab j) (D.annulus_blackboard j)
    coupon_blackboard := fun q ↦ black _ (P.coupon_support_subset_slab q) (D.coupon_blackboard q)
    regular := ?_
    separated_depth := fun _ _ ne eq ↦ H.surface.depthCoord_ne_of_location_eq ne eq
    double_points := ?_
    transverse := ?_
    interior_crossings := ?_
    coupon_contacts := ?_ },rfl,cross⟩
  · intro p hv
    obtain ⟨p,rfl⟩ := e.surjective p
    rw [vel,decomp] at hv
    have ⟨hx,hz⟩ := Prod.mk.inj hv
    rw [hx,zero_mul,zero_add] at hz
    exact D.regular p (Prod.ext hx ((mul_eq_zero.mp hz).resolve_right (pos ..).ne'))
  · rintro p q r hc hr
    obtain ⟨p,rfl⟩ := e.surjective p
    obtain ⟨q,rfl⟩ := e.surjective q
    obtain ⟨r,rfl⟩ := e.surjective r
    exact (D.double_points p q r ((cross p q).mp hc) (inj ((loc r).symm.trans (hr.trans (loc p))))).imp
      (congrArg e) (congrArg e)
  · rintro p q hc
    obtain ⟨p,rfl⟩ := e.surjective p
    obtain ⟨q,rfl⟩ := e.surjective q
    have old := (cross p q).mp hc
    rw [vel,vel,decomp,decomp,← old.1]
    have formula (u v : ℝ × ℝ) (a b : ℝ) :
        pictureArea (u.1,u.1*a+u.2*b) (v.1,v.1*a+v.2*b) = pictureArea u v*b := by unfold pictureArea; ring
    rw [formula]
    exact mul_ne_zero (D.transverse p q old) (pos ..).ne'
  · intro p q hc
    obtain ⟨p,rfl⟩ := e.surjective p
    obtain ⟨q,rfl⟩ := e.surjective q
    have inter (r : P.CorePoint) : H.surface.InteriorParameter (e r) ↔ P.InteriorParameter r := by
      obtain ⟨b | j,u⟩ := r <;> rfl
    exact ((inter p).and (inter q)).mpr (D.interior_crossings _ _ ((cross p q).mp hc))
  · intro p q
    obtain ⟨p,rfl⟩ := e.surjective p
    have att : H.surface.AttachedAt (e p) q ↔ P.AttachedAt p q := by obtain ⟨b | j,u⟩ := p <;> rfl
    rw [loc,att,← image_frame _ (inc q) (ct q) (onFrame q)]
    exact (inj.mem_set_image ..).trans (D.coupon_contacts p q)

end StandardProjection

end Turaev94.RibbonGraphs
