/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StandardPosition.AmbientFrames
public import Turaev94.RibbonGraphs.StandardPosition.FrameRotation
public import Turaev94.RibbonGraphs.StandardPosition.BandWinding
public import Turaev94.RibbonGraphs.StandardPosition.FramingAngle

/-!
# Concentrating framings by ambient isotopy

In smoothly varying transverse coordinates, move the framing of every band
and annulus to a prescribed integral turn on its marked window. The real
part of the framing coefficient is positive on either plateau. The theorem
controls the spatial derivative of the same isotopy on every strand.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.RibbonSurface

open Set Filter Function StandardPosition
open scoped ContDiff Topology

/-- Realize the winding concentration on the spatially embedded cores, fixing
every core and both free collars and preserving ambient germs at all coupons. -/
theorem exists_ambient_winding_rotation {k l : ℕ} (G : RibbonSurface k l)
    (Q : G.Strand → ℝ → Space →L[ℝ] ℂ) (J : G.Strand → ℝ → ℂ →L[ℝ] Space)
    (W : G.Strand → ℝ → Space) (sq : ∀ i, ContDiff ℝ ∞ (Q i))
    (sj : ∀ i, ContDiff ℝ ∞ (J i)) (sw : ∀ i, ContDiff ℝ ∞ (W i))
    (inv : ∀ i t, t ∈ Icc (0 : ℝ) 1 → LeftInverse (Q i t) (J i t))
    (kill : ∀ i t, t ∈ Icc (0 : ℝ) 1 → Q i t (deriv (G.coreCurve i) t) = 0)
    (nz : ∀ i t, t ∈ Icc (0 : ℝ) 1 → Q i t (W i t) ≠ 0)
    (ends : ∀ b (e : Base), 0 < (Q (.inl b) e.coordinate (W (.inl b) e.coordinate)).re)
    (per : ∀ j, Periodic (Q (.inr j)) 1 ∧ Periodic (J (.inr j)) 1 ∧ Periodic (W (.inr j)) 1)
    : ∃ n : G.Strand → ℤ, ∀ (v : G.Strand → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (v i)) →
      (∀ i, v i =ᶠ[𝓝 0] fun _ ↦ 0) → (∀ i, v i =ᶠ[𝓝 1] fun _ ↦ 1) →
      ∀ S : G.Strand → Set ℝ, (∀ i, IsCompact (S i)) → (∀ i, S i ⊆ Ioo 0 1) →
      ∃ (I : AmbientIsotopy) (_ : I.FixesCollars),
      (∀ q x, x ∈ (G.coupon q).support → I.endpoint =ᶠ[𝓝 x] id) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → I.endpoint (G.coreCurve i t) = G.coreCurve i t) ∧
      (∀ i t, t ∈ S i →
        Q i t (fderiv ℝ I.endpoint (G.coreCurve i t) (W i t)) = (‖Q i t (W i t)‖ : ℂ) *
          Complex.exp (((n i : ℝ)*(2*Real.pi)*v i t : ℝ)*Complex.I)) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → v i t = 0 ∨ v i t = 1 →
        0 < (Q i t (fderiv ℝ I.endpoint (G.coreCurve i t) (W i t))).re := by
  let f i t := Q i t (W i t)
  have sf i : ContDiff ℝ ∞ (f i) := (sq i).clm_apply (sw i)
  let phase (n : ℤ) (i : G.Strand) (v : ℝ → ℝ) t := (‖f i t‖ : ℂ) *
    Complex.exp (((n : ℝ)*(2*Real.pi)*v t : ℝ)*Complex.I)
  have chooseAngle (i) : ∃ n : ℤ, ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
      (v =ᶠ[𝓝 0] fun _ ↦ 0) → (v =ᶠ[𝓝 1] fun _ ↦ 1) →
      ∀ S : Set ℝ, IsCompact S → S ⊆ Ioo 0 1 → ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧
      (∀ b, i = .inl b → ∀ e : Base, α =ᶠ[𝓝 e.coordinate] fun _ ↦ 0) ∧
      (∀ j, i = .inr j → Periodic α 1) ∧
      (∀ t ∈ S, f i t * Complex.exp (α t*Complex.I) = phase n i v t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 ∨ v t = 1 → 0 < (f i t * Complex.exp (α t*Complex.I)).re := by
    cases i with
    | inl b =>
      obtain ⟨n,hn⟩ := exists_band_winding_rotation (sf _) (nz _) (ends b .bottom)
        (ends b .top)
      refine ⟨n,?_⟩
      intro v sv vlo vhi S cp ins
      obtain ⟨α,sa,supp,eq,pos⟩ := hn sv vlo.self_of_nhds vhi.self_of_nhds cp ins
      refine ⟨α,sa,fun _ _ e ↦ ?_,fun _ h ↦ (by cases h),eq,pos⟩
      have out : e.coordinate ∉ tsupport α := fun h ↦ by cases e <;> simpa [Base.coordinate] using supp h
      exact mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds out) fun _ h ↦ image_eq_zero_of_notMem_tsupport h
    | inr j =>
      have pf : Periodic (f (.inr j)) 1 := fun t ↦ by simp [f,(per j).1 t,(per j).2.2 t]
      have nz' (t) : f (.inr j) t ≠ 0 := by
        let w := toIcoMod (show (0 : ℝ) < 1 from zero_lt_one) 0 t
        have mem : w ∈ Ico (0 : ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one t
        have eq : f (.inr j) w = f (.inr j) t := pf.sub_zsmul_eq _
        exact eq ▸ nz _ w ⟨mem.1,mem.2.le⟩
      obtain ⟨n,hn⟩ := exists_annular_winding_rotation (sf _) nz' pf
      refine ⟨n,?_⟩
      intro v sv vlo vhi S cp ins
      obtain ⟨α,sa,pa,eq⟩ := hn sv vlo vhi
      refine ⟨α,sa,fun _ h ↦ (by cases h),fun _ _ ↦ pa,fun t ht ↦ eq t ⟨(ins ht).1.le,(ins ht).2.le⟩,?_⟩
      intro t ht hv
      rw [eq _ ht,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
      rcases hv with h|h <;> simpa [h,Real.cos_int_mul_two_pi] using norm_pos_iff.mpr (nz' t)
  choose n rotation using chooseAngle
  refine ⟨n,?_⟩
  intro v sv vlo vhi S cp ins
  choose α sa endsA perA target pos using fun i ↦ rotation i (v i) (sv i) (vlo i) (vhi i) (S i) (cp i) (ins i)
  let A i a t := frameRotation (Q i t) (J i t) (a * α i t)
  have smooth i : ContDiff ℝ ∞ (uncurry (A i)) := contDiff_frameRotation ((sq i).comp contDiff_snd)
    ((sj i).comp contDiff_snd) (contDiff_fst.mul ((sa i).comp contDiff_snd))
  obtain ⟨I,hi,germ,core⟩ := G.exists_ambient_core_frames A smooth
    (fun i t ↦ by simp [A,frameRotation_zero]) (fun i a b t ht ↦ by
      simp only [A,frameRotation_comp (inv i t ht),add_mul])
    (fun i a t ht ↦ frameRotation_fix _ _ (kill i t ht)) (fun b e ↦ by
      filter_upwards [endsA (.inl b) b rfl e] with t ht a
      simp [A,ht,frameRotation_zero]) (fun j a t ↦ by
      simp [A,(per j).1 t,(per j).2.1 t,perA (.inr j) j rfl t])
  have effect i t (ht : t ∈ Icc (0 : ℝ) 1) :
      Q i t (fderiv ℝ I.endpoint (G.coreCurve i t) (W i t)) = f i t * Complex.exp (α i t*Complex.I) := by
    rw [(core i t ht).2.fderiv]
    simpa [A,f] using coefficients_frameRotation (inv i t ht) (1*α i t) (W i t)
  exact ⟨I,hi,germ,fun i t ht ↦ (core i t ht).1,fun i t ht ↦
    (effect i t ⟨(ins i ht).1.le,(ins i ht).2.le⟩).trans (target i t ht),
    fun i t ht hv ↦ (effect i t ht).symm ▸ pos i t ht hv⟩

end Turaev94.RibbonGraphs.RibbonSurface
