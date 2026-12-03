/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import QuantumTopology.ReshetikhinTuraev.SurgerySum

/-!
# Evaluation of framed braid words in a pointed ribbon category
Degree lines have dimension one. The associator and the positive crossing act by
the scalars of the abelian cocycle. The framing correction is componentwise.
-/

@[expose] public section

namespace QuantumTopology

open TauCeti BraidGroup

variable (A K : Type*) [AddCommGroup A] [CommRing K]

/-- A normalized abelian 3-cocycle, in the associator direction (a+b)+c → a+(b+c). -/
structure AbelianCocycle where
  associator : A → A → A → Kˣ
  crossing : A → A → Kˣ
  unit_left (a b) : associator 0 a b = 1
  unit_mid (a b) : associator a 0 b = 1
  unit_right (a b) : associator a b 0 = 1
  cross_unit_left (a) : crossing 0 a = 1
  cross_unit_right (a) : crossing a 0 = 1
  pentagon (a b c d) : associator a b c * associator a (b + c) d * associator b c d =
    associator (a + b) c d * associator a b (c + d)
  hexagon_left (a b c) : associator a b c * crossing a (b + c) * associator b c a =
    crossing a b * associator b a c * crossing a c
  hexagon_right (a b c) : crossing (a + b) c * associator a c b =
    associator a b c * crossing b c * associator c a b * crossing a c

variable {A K} {n : ℕ}

/-- Scalar trace of the colored braid on the canonically pivotal degree lines. -/
noncomputable def pointedBraidTrace (c : AbelianCocycle A K) (w : BraidWord n)
    (color : ClosureComponent (n := n) w → A) : K := by
  classical
  exact ∏ j : Fin w.length,
    let i := w[j.val].1
    let label := color ∘ componentAt (n := n) w j.val
    let a := label (strand i)
    let b := label (strandSucc i)
    let precedingDegree := ∑ s ∈ Finset.univ.filter (· < strand i), label s
    let crossing := if w[j.val].2 = 1 then c.crossing a b else (c.crossing b a)⁻¹
    ((c.associator precedingDegree a b * crossing / c.associator precedingDegree b a : Kˣ) : K)

end QuantumTopology
