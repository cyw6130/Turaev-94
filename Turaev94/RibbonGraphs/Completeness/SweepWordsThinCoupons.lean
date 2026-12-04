/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Turaev94.RibbonGraphs.Completeness.RegularReading
public import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsTransport
import Turaev94.RibbonGraphs.Completeness.CoreSlicing
import Turaev94.RibbonGraphs.ProjectionProofs.GraphEventHeightsIsotopy
import Turaev94.RibbonGraphs.ProjectionProofs.MorseToSliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeight
import Turaev94.RibbonGraphs.ProjectionProofs.SlicingUniqueness

/-!
# Changing coupon heights in a complete slicing

A smooth increasing change of the ambient height carries all crossing and
extremal parameters to the same material parameters. When coupon midpoints
map to midpoints it carries the horizontal cut fibers there as well.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory Set Function Filter
open scoped Topology ContDiff

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
variable {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem second_deriv_comp_at_critical {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {u : ℝ} (h : deriv f u = 0) :
    deriv (deriv (g ∘ f)) u = deriv g (f u) * deriv (deriv f) u := by
  have df : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have dg : ContDiff ℝ ∞ (deriv g) := hg.deriv'
  have eq : deriv (g ∘ f) = (deriv g ∘ f) * deriv f := funext fun x ↦
    deriv_comp x (hg.differentiable (by decide) _) (hf.differentiable (by decide) _)
  rw [eq,deriv_mul ((dg.comp hf).differentiable (by decide) u) (df.differentiable (by decide) u),
    h,mul_zero,zero_add,Function.comp_apply]

/-- Reparametrize height by a smooth, collar-fixing map with positive derivative.
If the changes of height preserve the midpoint of each frame relative to its
two bases, the new generic slicing reads the very same word. -/
theorem SlicedProjection.exists_readWord_eq_mapHeight (d : D.SlicedProjection)
    (g : ℝ → ℝ) (sm : ContDiff ℝ ∞ g) (pos : ∀ z, 0 < deriv g z)
    {δ : ℝ} (hδ : 0 < δ) (collar : ∀ z, z ≤ δ ∨ 1-δ ≤ z → g z = z)
    (mid : ∀ q, let F := D.frame q
      g ((F.bottom+F.top)/2) = (g F.bottom+g F.top)/2) :
    ∃ (I : AmbientIsotopy) (hi : I.FixesCollars) (E : StandardProjection (G.moved I hi))
      (e : E.SlicedProjection), (∀ p : Space, I.endpoint p = (p.1,p.2.1,g p.2.2)) ∧
      E.frame = (fun q ↦ (D.frame q).mapHeight g (strictMono_of_deriv_pos pos)) ∧
      e.readWord = d.readWord := by
  let inc := strictMono_of_deriv_pos pos
  obtain ⟨I,hi,endp⟩ := exists_ambientIsotopy_of_increasing_height (fun _ ↦ g)
    (sm.comp contDiff_snd) (fun _ ↦ pos) hδ (fun _ ↦ collar)
  obtain ⟨E,frames,over⟩ := D.exists_movedVerticalProjection I hi (fun _ ↦ g)
    (sm.comp contDiff_snd) (fun _ ↦ pos) endp (fun _ ↦ g) (fun _ ↦ inc)
    (fun _ ↦ sm.continuous) (fun _ _ _ ↦ rfl)
  let H := G.moved I hi
  let P := G.surface
  let M := P.moved I hi
  let m := P.movedCorePoints I hi
  let v := Event.moveEquiv (G := G) I hi
  have idx (p : P.CorePoint) : (m p).1 = p.1 := by obtain ⟨_ | _,_⟩ := p <;> rfl
  have arg (p : P.CorePoint) : (m p).2.val = p.2.val := by obtain ⟨_ | _,_⟩ := p <;> rfl
  have arc (i : P.Strand) (u : ℝ) : M.projectedCore i u =
      ((P.projectedCore i u).1,g (P.projectedCore i u).2) :=
    P.moved_projectedCore_vertical (h := fun _ ↦ g) I hi endp i u
  have ht (i : P.Strand) : M.heightFunction i = g ∘ P.heightFunction i :=
    funext fun u ↦ congrArg Prod.snd (arc i u)
  have hs (i : P.Strand) : ContDiff ℝ ∞ (P.heightFunction i) := (P.contDiff_projectedCore i).snd
  have loc (p : P.CorePoint) : M.location (m p) = ((P.location p).1,g (P.location p).2) := by
    unfold RibbonSurface.location
    rw [arg,idx,arc]
  have zvel (p : P.CorePoint) : (M.tangent (m p)).2 = deriv g (P.location p).2 * (P.tangent p).2 := by
    rw [← M.deriv_heightFunction,arg,idx,ht,deriv_comp _ (sm.differentiable (by decide) _)
      ((hs _).differentiable (by decide) _),P.deriv_heightFunction]
    rfl
  have xvel (p : P.CorePoint) : (M.tangent (m p)).1 = (P.tangent p).1 := by
    let i := p.1
    have dx (u : ℝ) : deriv (fun w ↦ (M.projectedCore i w).1) u =
        deriv (fun w ↦ (P.projectedCore i w).1) u :=
      congrArg (fun k : ℝ → ℝ ↦ deriv k u) (funext fun w ↦ by rw [arc])
    unfold RibbonSurface.tangent
    rw [arg,idx]
    have fst_deriv (f : ℝ → ℝ × ℝ) (hf : Differentiable ℝ f) (u : ℝ) :
        deriv (fun w ↦ (f w).1) u = (deriv f u).1 :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := f u)).comp_hasDerivAt u (hf u).hasDerivAt).deriv
    exact (fst_deriv _ ((M.contDiff_projectedCore i).differentiable (by decide)) _).symm.trans
      ((dx _).trans (fst_deriv _ ((P.contDiff_projectedCore i).differentiable (by decide)) _))
  have interior (p : P.CorePoint) : M.InteriorParameter (m p) ↔ P.InteriorParameter p := by
    obtain ⟨_ | _,_⟩ := p <;> rfl
  have occurs (a : Event G) : (v a).Occurs ↔ a.Occurs := by
    cases a with
    | coupon => rfl
    | crossing p q => exact over p q
    | minimum p =>
      change M.InteriorParameter (m p) ∧ IsLocalMin (M.heightFunction (m p).1) (m p).2.val ↔ _
      rw [arg,idx,interior,ht]
      exact and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun _ ↦ inc.le_iff_le)
    | maximum p =>
      change M.InteriorParameter (m p) ∧ IsLocalMax (M.heightFunction (m p).1) (m p).2.val ↔ _
      rw [arg,idx,interior,ht]
      exact and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun _ ↦ inc.le_iff_le)
  have levels (a : Event G) : (v a).lower E = g (a.lower D) ∧
      (v a).upper E = g (a.upper D) ∧ (v a).left E = a.left D := by
    cases a with
    | coupon q => simp only [v,Event.moveEquiv,Equiv.coe_fn_mk,Event.lower,Event.upper,Event.left,
        frames,CouponFrame.mapHeight,and_self]
    | crossing p _ | minimum p | maximum p =>
      exact ⟨congrArg Prod.snd (loc p),congrArg Prod.snd (loc p),(by have h := congrArg Prod.fst (loc p); exact h)⟩
  have curvature (p : P.CorePoint) (hz : deriv (P.heightFunction p.1) p.2.val = 0) :
      deriv (deriv (M.heightFunction (m p).1)) (m p).2.val =
        deriv g (P.location p).2 * deriv (deriv (P.heightFunction p.1)) p.2.val := by
    rw [arg,idx,ht,second_deriv_comp_at_critical (hs _) sm hz]
    rfl
  have gen : E.IsGeneric := by
    constructor
    · apply (d.generic.finite.image v).subset
      intro a ha
      obtain ⟨b,rfl⟩ := v.surjective a
      exact ⟨b,(occurs b).mp ha,rfl⟩
    · intro a b ha hb ne
      obtain ⟨a,rfl⟩ := v.surjective a
      obtain ⟨b,rfl⟩ := v.surjective b
      rw [(levels a).1,(levels b).1,(levels a).2.1,(levels b).2.1]
      exact (d.generic.isolated a b ((occurs a).mp ha) ((occurs b).mp hb) (fun h ↦ ne (congrArg v h))).imp
        (fun h ↦ inc h) (fun h ↦ inc h)
    · intro p hz
      obtain ⟨p,rfl⟩ := m.surjective p
      change (M.tangent (m p)).2 = 0 at hz
      rw [zvel] at hz
      exact (d.generic.critical_extremum p ((mul_eq_zero.mp hz).resolve_left (pos _).ne')).imp
        (occurs (.minimum p)).mpr (occurs (.maximum p)).mpr
    · intro p hp
      obtain ⟨p,rfl⟩ := m.surjective p
      have old := (occurs (.minimum p)).mp hp
      erw [curvature p old.2.deriv_eq_zero]
      exact mul_pos (pos _) (d.generic.min_nondegenerate p old)
    · intro p hp
      obtain ⟨p,rfl⟩ := m.surjective p
      have old := (occurs (.maximum p)).mp hp
      erw [curvature p old.2.deriv_eq_zero]
      exact mul_neg_of_pos_of_neg (pos _) (d.generic.max_nondegenerate p old)
  obtain ⟨e⟩ := gen.nonempty_slicedProjection
  have read (f : LocalFeature H) : ∃ a : LocalFeature G, v a.event = f.event ∧ a.read = f.read := by
    have dir (p : P.CorePoint) : M.direction (m p).1 = P.direction p.1 := by
      obtain ⟨_ | _,_⟩ := p <;> rfl
    have color (p : P.CorePoint) : strandColor H (m p).1 = strandColor G p.1 := by
      obtain ⟨_ | _,_⟩ := p <;> rfl
    have rc (p : P.CorePoint) (a b) : regularColor H (m p) a = regularColor G p b := by
      unfold regularColor
      have sign : 0 < M.direction (m p).1 * (M.tangent (m p)).2 ↔
          0 < P.direction p.1 * (P.tangent p).2 := by
        rw [dir,zvel,mul_left_comm,mul_pos_iff_of_pos_left (pos _)]
      exact if_congr sign (congrArg SignedColor.up (color p)) (congrArg SignedColor.down (color p))
    cases f with
    | coupon q => exact ⟨.coupon q,rfl,rfl⟩
    | crossing p q ho hp hq =>
      obtain ⟨p,rfl⟩ := m.surjective p
      obtain ⟨q,rfl⟩ := m.surjective q
      have old := (over p q).mp ho
      have np := right_ne_zero_of_mul (zvel p ▸ hp)
      have nq := right_ne_zero_of_mul (zvel q ▸ hq)
      refine ⟨.crossing p q old np nq,rfl,?_⟩
      simp only [LocalFeature.read]
      erw [rc p hp np,rc q hq nq]
      apply if_congr _ rfl rfl
      erw [xvel p,xvel q,zvel p,zvel q,old.1,div_mul_eq_div_div_swap,div_mul_eq_div_div_swap,
        div_lt_div_iff_of_pos_right (pos _)]
    | minimum p h =>
      obtain ⟨p,rfl⟩ := m.surjective p
      refine ⟨.minimum p ((occurs (.minimum p)).mp h),rfl,?_⟩
      simp only [LocalFeature.read]
      erw [dir p,xvel p,color p]
    | maximum p h =>
      obtain ⟨p,rfl⟩ := m.surjective p
      refine ⟨.maximum p ((occurs (.maximum p)).mp h),rfl,?_⟩
      simp only [LocalFeature.read]
      erw [dir p,xvel p,color p]
  refine ⟨I,hi,E,e,endp,frames,Eq.symm ?_⟩
  let bij := v.subtypeEquiv (fun a ↦ (occurs a).symm)
  apply d.readWord_eq_of_event_continuation e bij
  · intro a b h
    change (v a.val).lower E < (v b.val).lower E
    rw [(levels _).1,(levels _).1]
    exact inc h
  · intro A B hit
    change v A.feature.event = B.feature.event at hit
    obtain ⟨f,ev,letter⟩ := read B.feature
    have same := LocalFeature.event_injective (v.injective (ev.trans hit.symm))
    refine ⟨same ▸ letter,?_⟩
    have middle (a : Event G) :
        (g (a.lower D) + g (a.upper D))/2 = g ((a.lower D + a.upper D)/2) := by
      cases a with
      | coupon q => exact (mid q).symm
      | crossing | minimum | maximum => simp [Event.lower,Event.upper]
    rw [← hit,(levels _).1,(levels _).2.1,(levels _).2.2,middle]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg Set.ncard
    ext u
    have dom : M.coreDomain i = P.coreDomain i := by cases i <;> rfl
    change (_ ∧ _) ↔ (u ∈ M.coreDomain i ∧ _)
    erw [dom,arc i u,inc.injective.eq_iff]

private theorem exists_centered_height_change (c : ℝ) {a b r : ℝ}
    (ha : 0 < a) (hab : a < b) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧
      (∀ z, |z-c| ≤ a → g z = c+r*(z-c)) ∧ (∀ z, b ≤ |z-c| → g z = z) := by
  let k := b^2-a^2
  have hk : 0 < k := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide))
  let u (z : ℝ) := ((z-c)^2-a^2)/k
  let w (z : ℝ) := r + (1-r)*Real.smoothTransition (u z)
  let g (z : ℝ) := c+w z*(z-c)
  have us : ContDiff ℝ ∞ u := (((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _
  have ws : ContDiff ℝ ∞ w :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp us))
  refine ⟨g,contDiff_const.add (ws.mul (contDiff_id.sub contDiff_const)),?_,?_,?_⟩
  · intro z
    have du : HasDerivAt u (2*(z-c)/k) z := by
      simpa using (((((hasDerivAt_id z).sub_const c).pow 2).sub_const (a^2)).div_const k)
    have ds := (Real.smoothTransition.contDiff.differentiable (n := (⊤ : ℕ∞)) (by decide) (u z)).hasDerivAt
    have dw := ((ds.comp z du).const_mul (1-r)).const_add r
    have dg := (dw.mul ((hasDerivAt_id z).sub_const c)).const_add c
    change 0 < deriv g z
    have formula : deriv g z =
        (1-r)*deriv Real.smoothTransition (u z)*2/k*(z-c)^2 + w z := by
      rw [show deriv g z = _ from dg.deriv]
      dsimp [w]
      ring
    rw [formula]
    have nonneg := Real.smoothTransition.monotone.deriv_nonneg (x := u z)
    have hw : 0 < w z := add_pos_of_pos_of_nonneg hr
      (mul_nonneg (sub_nonneg.mpr hr') (Real.smoothTransition.nonneg _))
    exact add_pos_of_nonneg_of_pos (by positivity [sub_nonneg.mpr hr']) hw
  · intro z hz
    have le : u z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith only [sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2])) hk.le
    simp only [g,w,Real.smoothTransition.zero_of_nonpos le,mul_zero,add_zero]
  · intro z hz
    have sq : b^2 ≤ (z-c)^2 := by simpa only [sq_abs] using
      (pow_le_pow_left₀ (ha.le.trans hab.le) hz 2)
    have le : 1 ≤ u z := (one_le_div hk).mpr (sub_le_sub_right sq _)
    simp only [g,w,Real.smoothTransition.one_of_one_le le,mul_one]
    ring

/-- Simultaneously shrink each coupon about its own central height to any
prescribed positive half-height at most its original half-height. The new
surface has a complete slicing with exactly the original word. -/
theorem SlicedProjection.exists_readWord_eq_shrink_coupons (d : D.SlicedProjection)
    (η : Fin G.surface.coupons → ℝ) (positive : ∀ q, 0 < η q)
    (small : ∀ q, η q ≤ ((D.frame q).top - (D.frame q).bottom)/2) :
    ∃ (I : AmbientIsotopy) (hi : I.FixesCollars) (E : StandardProjection (G.moved I hi))
      (e : E.SlicedProjection), e.readWord = d.readWord ∧ ∀ q,
        let F := D.frame q
        let c := (F.bottom + F.top)/2
        (E.frame q).left = F.left ∧ (E.frame q).right = F.right ∧ (E.frame q).depth = F.depth ∧
        (E.frame q).bottom = c-η q ∧ (E.frame q).top = c+η q := by
  classical
  let c q := ((D.frame q).bottom + (D.frame q).top)/2
  let a q := ((D.frame q).top - (D.frame q).bottom)/2
  have ha q : 0 < a q := half_pos (sub_pos.mpr (D.frame q).height_pos)
  have low q : (D.frame q).bottom = c q - a q := by dsimp [c,a]; ring
  have high q : (D.frame q).top = c q + a q := by dsimp [c,a]; ring
  have gap : ∀ᶠ ε : ℝ in 𝓝 0, (∀ q, 2*ε < (D.frame q).bottom ∧ (D.frame q).top < 1-2*ε) ∧
      ∀ q p, q ≠ p → (D.frame q).top+ε < (D.frame p).bottom ∨ (D.frame p).top < (D.frame q).bottom-ε := by
    apply Filter.Eventually.and
    · apply eventually_all.mpr
      intro q
      have h := (Event.coupon q).heights_interior D trivial
      filter_upwards [eventually_lt_nhds (half_pos h.1.1),
        eventually_lt_nhds (half_pos (sub_pos.mpr h.2.2))] with ε h₁ h₂
      change ε < (D.frame q).bottom/2 at h₁
      change ε < (1-(D.frame q).top)/2 at h₂
      constructor <;> linarith only [h₁,h₂]
    · apply eventually_all.mpr
      intro q
      apply eventually_all.mpr
      intro p
      by_cases eq : q = p
      · exact Eventually.of_forall fun _ ne ↦ (ne eq).elim
      rcases d.generic.isolated (.coupon q) (.coupon p) trivial trivial
        (fun h ↦ eq (Event.coupon.inj h)) with lt | lt
      · have h : (D.frame q).top < (D.frame p).bottom := lt
        filter_upwards [eventually_lt_nhds (sub_pos.mpr h)] with ε he _
        exact Or.inl (by linarith only [he])
      · have h : (D.frame p).top < (D.frame q).bottom := lt
        filter_upwards [eventually_lt_nhds (sub_pos.mpr h)] with ε he _
        exact Or.inr (by linarith only [he])
  obtain ⟨ε,⟨boundary,separate⟩,hε⟩ := ((gap.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  change 0 < ε at hε
  let ratio q := η q / a q
  have ratio_le q : ratio q ≤ 1 := (div_le_one (ha q)).mpr (small q)
  choose g smooth der inside outside using
    (fun q ↦ exists_centered_height_change (c q) (ha q) (lt_add_of_pos_right _ hε)
      (div_pos (positive q) (ha q)) (ratio_le q))
  have bounds q {z : ℝ} (hz : |z-c q| ≤ a q) :
      |(c q + ratio q * (z-c q))-c q| ≤ a q := by
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (div_pos (positive q) (ha q)).le]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ratio_le q)).trans hz
  have away {q p} (ne : q ≠ p) {z : ℝ} (hz : |z-c p| ≤ a p) : a q+ε ≤ |z-c q| := by
    rcases separate q p ne with h | h
    · rw [high,low] at h
      exact (by linarith only [(abs_le.mp hz).1,h] : a q+ε ≤ z-c q).trans (le_abs_self _)
    · rw [high,low] at h
      exact (by linarith only [(abs_le.mp hz).2,h] : a q+ε ≤ -(z-c q)).trans (neg_le_abs _)
  have combine (S : Finset (Fin G.surface.coupons)) :
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, 0 < deriv f z) ∧
        (∀ z, z ≤ ε ∨ 1-ε ≤ z → f z = z) ∧
        ∀ q z, |z-c q| ≤ a q → f z = if q ∈ S then c q+ratio q*(z-c q) else z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,contDiff_id,fun _ ↦ by simp,fun _ _ ↦ rfl,by simp⟩
    | @insert q S fresh ih =>
      obtain ⟨f,fs,fd,collar,onFrame⟩ := ih
      refine ⟨g q ∘ f,(smooth q).comp fs,fun z ↦ ?_,fun z hz ↦ ?_,?_⟩
      · rw [deriv_comp _ ((smooth q).differentiable (by decide) _) (fs.differentiable (by decide) _)]
        exact mul_pos (der q _) (fd _)
      · rw [Function.comp_apply,collar z hz]
        apply outside
        obtain ⟨left,right⟩ := boundary q
        rcases hz with h | h
        · rw [low] at left
          exact (by linarith only [left,h] : a q+ε ≤ -(z-c q)).trans (neg_le_abs _)
        · rw [high] at right
          exact (by linarith only [right,h] : a q+ε ≤ z-c q).trans (le_abs_self _)
      · intro p z hz
        rw [Function.comp_apply,onFrame p z hz]
        by_cases eq : q = p
        · subst p
          simpa [fresh] using inside q z hz
        · by_cases mem : p ∈ S
          · simp only [mem,ite_true,Finset.mem_insert,or_true]
            exact outside q _ (away eq (bounds p hz))
          · simp only [mem,ite_false,Finset.mem_insert,Ne.symm eq,or_self]
            exact outside q _ (away eq hz)
  obtain ⟨f,fs,fd,collar,onFrame⟩ := combine Finset.univ
  simp only [Finset.mem_univ,ite_true] at onFrame
  have bot q : f (D.frame q).bottom = c q-η q := by
    rw [low,onFrame]
    · dsimp only [ratio]
      field_simp [(ha q).ne']
      ring
    · simp [abs_of_nonneg (ha q).le]
  have top q : f (D.frame q).top = c q+η q := by
    rw [high,onFrame]
    · dsimp only [ratio]
      field_simp [(ha q).ne']
      ring
    · simp [abs_of_nonneg (ha q).le]
  have middle q : f (c q) = (f (D.frame q).bottom + f (D.frame q).top)/2 := by
    rw [onFrame q (c q) (by simpa only [sub_self,abs_zero] using (ha q).le),bot,top]
    ring
  obtain ⟨I,hi,E,e,_,fr,read⟩ := d.exists_readWord_eq_mapHeight f fs fd hε collar middle
  refine ⟨I,hi,E,e,read,fun q ↦ ?_⟩
  rw [fr]
  exact ⟨rfl,rfl,rfl,bot q,top q⟩

end Turaev94.RibbonGraphs.StandardProjection
