/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.KnotTheory.BraidWord.PDCode
public import QuantumTopology.ModularCategory.Basic

/-!
# Framed braid closures, coloring sums and surgery normalization
-/

@[expose] public section

namespace QuantumTopology

open CategoryTheory MonoidalCategory TauCeti
open scoped BigOperators

universe w v u t

noncomputable section

section BraidClosure

open BraidGroup

/-- Orbits of the endpoint permutation, including the fixed strands. -/
abbrev ClosureComponent {n : ℕ} (w : BraidWord n) :=
  Quotient (Equiv.Perm.SameCycle.setoid (permHom n (BraidWord.toBraid (n := n) w)))

/-- The incoming component at a position after traversing the first j letters. -/
def componentAt {n : ℕ} (w : BraidWord n) (j : ℕ) (s : Fin n) : ClosureComponent (n := n) w :=
  Quotient.mk _ (permHom n (BraidWord.toBraid (n := n) (w.take j)) s)

/-- Signed crossings with both incoming strands on the specified closure component. -/
def selfWrithe {n : ℕ} (w : BraidWord n) (c : ClosureComponent (n := n) w) : ℤ := by
  classical
  exact ∑ j : Fin w.length,
    let i := w[j.val].1
    if componentAt (n := n) w j.val (strand i) = c ∧
      componentAt (n := n) w j.val (strandSucc i) = c
    then (w[j.val].2 : ℤ) else 0

/-- Correct the blackboard trace of each cycle colouring to its prescribed absolute framings. -/
def braidClosureSum {K I : Type*} [CommRing K] [Fintype I] {n : ℕ} (w : BraidWord n)
    (f : ClosureComponent (n := n) w → ℤ) (dim : I → K) (twist : I → Kˣ)
    (braidTrace : (ClosureComponent (n := n) w → I) → K) : K := by
  classical
  letI := Fintype.ofFinite (ClosureComponent (n := n) w)
  exact ∑ color, (∏ c, dim (color c) *
    ((twist (color c) ^ (f c - selfWrithe (n := n) w c) : Kˣ) : K)) * braidTrace color

/-- Linking matrix in a chosen enumeration of the closure components. Each mixed
crossing is counted with its sign, and the two components are unordered. -/
noncomputable def braidLinkingMatrix {n : ℕ} (w : BraidWord n) {m : ℕ}
    (components : Fin m ≃ ClosureComponent (n := n) w)
    (framing : ClosureComponent (n := n) w → ℤ) : Matrix (Fin m) (Fin m) ℤ := by
  classical
  exact fun c d ↦ if c = d then framing (components c) else
    (∑ j : Fin w.length,
      let i := w[j.val].1
      let x := componentAt (n := n) w j.val (strand i)
      let y := componentAt (n := n) w j.val (strandSucc i)
      if (x = components c ∧ y = components d) ∨ (x = components d ∧ y = components c)
      then (w[j.val].2 : ℤ) else 0) / 2

/-- The real linking matrix of a framed braid is Hermitian in every enumeration. -/
theorem braidLinkingMatrix_isHermitian {n m : ℕ} (w : BraidWord n)
    (e : Fin m ≃ ClosureComponent (n := n) w) (f : ClosureComponent (n := n) w → ℤ) :
    ((braidLinkingMatrix (n := n) w e f).map ((↑) : ℤ → ℝ)).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial,
    braidLinkingMatrix]
  by_cases h : i = j
  · subst j
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    congr 2
    apply Finset.sum_congr rfl
    intro r _
    exact if_congr or_comm rfl rfl

end BraidClosure

section Sums

variable {K A I : Type*} [CommRing K]

/-- Polarization in the positive double-braiding convention. -/
def polar [AddCommGroup A] (q : A → Kˣ) (a h : A) : Kˣ := q (a + h) / (q a * q h)

/-- Matrix of polarization values; its rows are characters when `q` is a quadratic form. -/
def polarizationMatrix [AddCommGroup A] (q : A → Kˣ) : Matrix A A K :=
  fun a h ↦ (polar q a h : K)

/-- Kirby colouring of an evaluation on an ordered set of components. -/
def weightedSum [Fintype I] {m : ℕ} (dim : I → K) (eval : (Fin m → I) → K) : K := by
  classical
  exact ∑ color, (∏ c, dim (color c)) * eval color

/-- In the pointed case each unordered pair contributes its linking number once. -/
def pointedGaussSum [AddCommGroup A] [Fintype A] {m : ℕ} (q : A → Kˣ)
    (B : Matrix (Fin m) (Fin m) ℤ) : K := by
  classical
  exact ∑ a : Fin m → A, (∏ c, ((q (a c) ^ B c c : Kˣ) : K)) *
    ∏ c, ∏ d ∈ Finset.univ.filter (c < ·), ((polar q (a c) (a d) ^ B c d : Kˣ) : K)

end Sums

/-- Real inertia with multiplicity, ignoring the zero eigenspace. -/
def linkingSignature {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : (B.map ((↑) : ℤ → ℝ)).IsHermitian) : ℤ :=
  ∑ i : Fin m, if 0 < hB.eigenvalues i then (1 : ℤ) else if hB.eigenvalues i < 0 then -1 else 0

/-- Normalize a surgery sum using the number of rows and the real signature of its matrix. -/
def surgeryInvariant {K : Type*} [CommRing K] {m : ℕ} (anomaly rank : Kˣ)
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : (B.map ((↑) : ℤ → ℝ)).IsHermitian) (sum : K) : K :=
  let s := linkingSignature B hB
  ((anomaly ^ s * rank ^ (-s - (m : ℤ) - 1) : Kˣ) : K) * sum

/-- Normalize a family's weighted evaluation once the two normalization scalars
are available as units. This form also applies to premodular families on that domain. -/
def TuraevFamily.surgeryValue {K : Type w} [CommRing K] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [BalancedCategory C]
    [RibbonCategory C] [Preadditive C] [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C]
    {I : Type t} [Fintype I] (F : TuraevFamily K C I)
    (R : F.RankChoice) (hΔ : IsUnit (F.framedUnknotSum (-1))) (hD : IsUnit R.D)
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : (B.map ((↑) : ℤ → ℝ)).IsHermitian) (eval : (Fin m → I) → K) : K :=
  surgeryInvariant hΔ.unit hD.unit B hB
    (weightedSum F.colorDim eval)

/-- Rescale the Turaev normalization to value one on the empty surgery presentation. -/
def normalizedRT {K : Type*} [CommRing K] (rank : Kˣ) (tau : K) : K := (rank : K) * tau

end

end QuantumTopology
