/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.ProjectionProofs.FlatCouponsIsotopy
public import Turaev94.RibbonGraphs.ProjectionProofs.EventHeightProfile

/-!
# Compact localization and scaling of ambient shears

A translation by a position-dependent vector is a shear when its displacement
is constant along each translating line. Localize it on a compact family of
line segments, preserving the entire germ at their initial points. Every
zero of the displacement stays fixed, including zeros in the transition region.

Two successive model shears can be inserted at any positive scale small
enough that both compact tracks fit in the chosen open set. The conclusion
identifies the complete endpoint germ in the original model coordinates.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter Function
open scoped ContDiff Topology

/-- Realize a shear with compact support in the prescribed open set and with
its exact ambient germ on a compact set. Zeros of the displacement are fixed. -/
theorem exists_localized_shear (v : Space → Space) (sm : ContDiff ℝ ∞ v)
    (line : ∀ (a : ℝ) x, v (x + a • v x) = v x) {S U : Set Space}
    (hc : IsCompact S) (op : IsOpen U) (inside : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1)
    (track : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, x + a • v x ∈ U) :
    ∃ (I : AmbientIsotopy) (K : Set Space), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, I.endpoint x = x) ∧ (∀ x, ∃ a : ℝ, I.endpoint x = x + a • v x) ∧
      ∀ x ∈ S, I.endpoint =ᶠ[𝓝 x] fun y ↦ y + v y := by
  let f (a : ℝ) (x : Space) := x + a • v x
  have sf : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add (contDiff_fst.smul (sm.comp contDiff_snd))
  have add (a b x) : f a (f b x) = f (a+b) x := by
    simp only [f,line,add_smul]
    abel
  let T := uncurry f '' (Icc (0 : ℝ) 1 ×ˢ S)
  have hT : IsCompact T := (isCompact_Icc.prod hc).image sf.continuous
  obtain ⟨β,sβ,K,sub,one⟩ := exists_smooth_plateau hT op (by
    rintro y ⟨⟨a,x⟩,⟨ha,hx⟩,rfl⟩
    exact track a ha x hx)
  let step (a : ℝ) (x : Space) := x + (a*β x) • v x
  have ss : ContDiff ℝ ∞ (uncurry step) := contDiff_snd.add
    ((contDiff_fst.mul (sβ.comp contDiff_snd)).smul (sm.comp contDiff_snd))
  have outside (a x) (hx : x ∉ tsupport β) : step a x = x := by
    simp [step,image_eq_zero_of_notMem_tsupport hx]
  have ev := eventually_exists_of_compact_family ss K (fun x hx ↦ inside x (sub hx)) outside
    (by funext x; simp [step])
  obtain ⟨n,⟨J,hJ,_⟩,hn⟩ := ((tendsto_one_div_atTop_nhds_zero_nat.eventually ev).and
    (eventually_gt_atTop 0)).exists
  let d : ℝ := 1/n
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have total : (n : ℝ)*d = 1 := by dsimp [d]; field_simp
  have iter (m : ℕ) (le : m ≤ n) : ∃ I : AmbientIsotopy, (∀ x ∉ tsupport β, I.endpoint x = x) ∧
      (∀ x, ∃ a : ℝ, I.endpoint x = x + a • v x) ∧ ∀ x ∈ S, I.endpoint =ᶠ[𝓝 x] f (m*d) := by
    induction m with
    | zero =>
      exact ⟨.refl,fun _ _ ↦ rfl,fun x ↦ ⟨0,by simp [AmbientIsotopy.refl,AmbientIsotopy.endpoint]⟩,fun x _ ↦ Eventually.of_forall fun y ↦ by
        simp [f,AmbientIsotopy.endpoint,AmbientIsotopy.refl]⟩
    | succ m ih =>
      obtain ⟨A,fa,za,agree⟩ := ih (Nat.le_of_succ_le le)
      refine ⟨A.trans J,?_,?_,?_⟩
      · intro x hx
        change J.endpoint (A.endpoint x) = x
        rw [fa x hx,hJ,outside _ _ hx]
      · intro x
        obtain ⟨b,hb⟩ := za x
        refine ⟨b + d * β (A.endpoint x),?_⟩
        change J.endpoint (A.endpoint x) = _
        rw [hJ,hb]
        simp only [step,line,add_smul,add_assoc,d]
      · intro x hx
        have bd : (m : ℝ)*d ∈ Icc 0 1 :=
          ⟨mul_nonneg (Nat.cast_nonneg _) (one_div_pos.mpr pos).le,total ▸
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le le) (one_div_pos.mpr pos).le⟩
        have core : f (m*d) x ∈ T := ⟨(m*d,x),⟨bd,hx⟩,rfl⟩
        have neigh := (one _ core).comp_tendsto
          ((sf.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousAt (x := x) :
            Tendsto (f (m*d)) (𝓝 x) (𝓝 (f (m*d) x)))
        filter_upwards [agree x hx,neigh] with y hy hy'
        change J.endpoint (A.endpoint y) = _
        rw [hy,hJ]
        change f (d * β (f (m*d) y)) (f (m*d) y) = _
        change β (f (m*d) y) = 1 at hy'
        rw [hy',mul_one,add]
        congr 2
        push_cast
        ring
  obtain ⟨I,fix,zero,germ⟩ := iter n le_rfl
  exact ⟨I,_,K,sub,fix,zero,fun x hx ↦ by simpa [total,f] using germ x hx⟩

end Turaev94.RibbonGraphs.AmbientIsotopy

namespace Turaev94.RibbonGraphs.AmbientIsotopy

open Set Filter Function
open scoped ContDiff Topology

private theorem eventually_scale_track {T U : Set Space} (hT : IsCompact T)
    {c : Space} (nb : U ∈ 𝓝 c) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ u ∈ T, c + r • u ∈ U := by
  apply hT.eventually_forall_of_forall_eventually
  intro u _
  have ct : Continuous (fun p : ℝ × Space ↦ c+p.1 • p.2) := continuous_const.add (continuous_fst.smul continuous_snd)
  exact ct.continuousAt.preimage_mem_nhds (by simpa using nb)

/-- Insert the composite of two model shears in an arbitrarily specified open
neighborhood. The compact model set may include edges and corners. -/
theorem exists_scaled_shears (v w : Space → Space) (sv : ContDiff ℝ ∞ v) (sw : ContDiff ℝ ∞ w)
    (lv : ∀ (a : ℝ) x, v (x + a • v x) = v x) (lw : ∀ (a : ℝ) x, w (x + a • w x) = w x)
    {S U : Set Space} (hc : IsCompact S) (op : IsOpen U) (inside : ∀ x ∈ U, x.2.2 ∈ Ioo (0 : ℝ) 1)
    {c : Space} (mem : c ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (I : AmbientIsotopy) (K : Set Space), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, I.endpoint x = x) ∧
      (∀ y, v y = 0 → w y = 0 → I.endpoint (c+r • y) = c+r • y) ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x,
        I.endpoint (c + r • y) = c + r • ((y+v y) + w (y+v y)) := by
  let f (g : Space → Space) (p : ℝ × Space) := p.2 + p.1 • g p.2
  have cont {g : Space → Space} (hg : Continuous g) : Continuous (f g) :=
    continuous_snd.add (continuous_fst.smul (hg.comp continuous_snd))
  let Q := (fun x ↦ x + v x) '' S
  have hQ : IsCompact Q := hc.image (continuous_id.add sv.continuous)
  let T := f v '' (Icc (0 : ℝ) 1 ×ˢ S) ∪ f w '' (Icc (0 : ℝ) 1 ×ˢ Q)
  have hT : IsCompact T := ((isCompact_Icc.prod hc).image (cont sv.continuous)).union
    ((isCompact_Icc.prod hQ).image (cont sw.continuous))
  filter_upwards [(eventually_scale_track hT (op.mem_nhds mem)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r small hr
  let d (x : Space) := c + r • x
  let u (x : Space) := r⁻¹ • (x-c)
  have du (x : Space) : u (d x) = x := by simp [u,d,smul_smul,ne_of_gt hr]
  have cd : ContDiff ℝ ∞ d := contDiff_const.add ((contDiff_const (c := r)).smul (contDiff_id (E := Space)))
  have cu : ContDiff ℝ ∞ u := (contDiff_const (c := r⁻¹)).smul (contDiff_id.sub (contDiff_const (c := c)))
  have scaled {A : Set Space} (hA : IsCompact A) (g : Space → Space) (hg : ContDiff ℝ ∞ g)
      (line : ∀ (a : ℝ) x, g (x+a • g x) = g x) (track : f g '' (Icc 0 1 ×ˢ A) ⊆ T) :
      ∃ (J : AmbientIsotopy) (K : Set Space), IsCompact K ∧ K ⊆ U ∧ (∀ x ∉ K, J.endpoint x = x) ∧
        (∀ y, g y = 0 → J.endpoint (d y) = d y) ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, J.endpoint (d y) = d (y + g y) := by
    let V x := r • g (u x)
    have cast (x : Space) (a : ℝ) : u (x+a • V x) = u x + a • g (u x) := by
      dsimp only [u,V]
      rw [add_sub_right_comm,smul_add,smul_smul,smul_smul]
      congr 2
      field_simp [(show r ≠ 0 from ne_of_gt hr)]
    have agree (x : Space) (a : ℝ) : d x + a • V (d x) = d (x + a • g x) := by
      dsimp only [V,d]
      rw [du,smul_add,add_assoc,smul_comm a r]
    obtain ⟨J,K,hK,sub,fix,lines,germ⟩ := exists_localized_shear V ((contDiff_const (c := r)).smul (hg.comp cu))
      (fun a x ↦ by dsimp only [V]; rw [cast,line]) (hA.image cd.continuous) op inside (by
        rintro a ha _ ⟨x,hx,rfl⟩
        rw [agree]
        exact small _ (track ⟨(a,x),⟨ha,hx⟩,rfl⟩))
    have stationary (y : Space) (hy : g y = 0) : J.endpoint (d y) = d y := by
      obtain ⟨a,he⟩ := lines (d y)
      simpa only [V,du,hy,smul_zero,add_zero] using he
    refine ⟨J,K,hK,sub,fix,stationary,fun x hx ↦ ?_⟩
    filter_upwards [(germ _ ⟨x,hx,rfl⟩).comp_tendsto cd.continuous.continuousAt] with y hy
    exact hy.trans (by simpa using agree y 1)
  obtain ⟨I,A,hA,subA,fixA,zeroA,ga⟩ := scaled hc v sv lv subset_union_left
  obtain ⟨J,B,hB,subB,fixB,zeroB,gb⟩ := scaled hQ w sw lw subset_union_right
  refine ⟨I.trans J,A ∪ B,hA.union hB,union_subset subA subB,?_,?_,?_⟩
  · intro x hx
    change J.endpoint (I.endpoint x) = x
    rw [fixA x (fun h ↦ hx (.inl h)),fixB x (fun h ↦ hx (.inr h))]
  · intro y hv hw
    exact (congrArg J.endpoint (zeroA y hv)).trans (zeroB y hw)
  · intro x hx
    have ct : Continuous (fun y ↦ y+v y) := continuous_id.add sv.continuous
    filter_upwards [ga x hx,ct.continuousAt (x := x) |>.eventually (gb _ ⟨x,hx,rfl⟩)] with y hy hz
    exact (congrArg J.endpoint hy).trans hz

end Turaev94.RibbonGraphs.AmbientIsotopy
