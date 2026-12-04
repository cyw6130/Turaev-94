/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.CoreAlignment

/-!
# The push-offs of arbitrary surgery projections on the original link

Pull the radial circles of each sliced annulus back to the input pair, following
the chart direction and the projection's positive angular reparametrization.
The middle circle is the parametrized input knot. Every other radial level is
a push-off with the same absolute linking number, for every choice of projection.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Real Set Function
open scoped ContDiff

/-- A change of radian coordinate written in turns. -/
noncomputable def AngularReparametrization.turns (r : AngularReparametrization) (s : ℝ) : ℝ :=
  r.angle (2*π*s)/(2*π)

theorem AngularReparametrization.contDiff_turns (r : AngularReparametrization) :
    ContDiff ℝ ∞ r.turns :=
  (r.smooth.comp (contDiff_const.mul contDiff_id)).div_const _

theorem AngularReparametrization.turns_add_one (r : AngularReparametrization) (s : ℝ) :
    r.turns (s+1) = r.turns s+1 := by
  simp [turns,mul_add,r.degree_one,add_div,two_pi_pos.ne']

namespace PeriodicSpaceCurve

/-- Change the parameter around a periodic spatial curve by positive degree one. -/
noncomputable def reparametrize (a : PeriodicSpaceCurve) (r : AngularReparametrization) : PeriodicSpaceCurve where
  point := a.point ∘ r.turns
  smooth := a.smooth.comp r.contDiff_turns
  periodic s := by simpa only [Function.comp_apply,r.turns_add_one] using a.periodic (r.turns s)

/-- The linking number is preserved by independent positive degree-one
changes of the two angular coordinates. -/
theorem HasLinkingNumber.reparametrize {a b : PeriodicSpaceCurve} {n : ℤ} (h : a.HasLinkingNumber b n)
    (sep : Disjoint (range a.point) (range b.point)) (r s : AngularReparametrization) :
    (a.reparametrize r).HasLinkingNumber (b.reparametrize s) n :=
  ((linkHomotopic_of_degree_one sep r.turns s.turns r.contDiff_turns s.contDiff_turns
    r.turns_add_one s.turns_add_one (fun _ ↦ rfl) (fun _ ↦ rfl)).hasLinkingNumber_iff n).mp h

end PeriodicSpaceCurve

namespace ColoredSurgeryProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] {m : ℕ} {P : SurgeryPair C m}
    {color : Fin m → C} (p : ColoredSurgeryProjection P color)

/-- Pull a radial circle of the sliced annulus back by the inverse ambient
isotopy, with the same angular parametrization as the original surgery core. -/
noncomputable def pulledBackParallel (i : Fin m) (v : Icc (0 : ℝ) 1) : PeriodicSpaceCurve :=
  let A := p.whole.surface.annulus (p.pieces.annuli (.inr i))
  let c := A.parallelCurve v
  (((if A.increasing then c else c.reverse).reparametrize (p.reparam i)).map p.ambient.symm)

/-- Pullback at the middle level gives the original parametrized knot. -/
theorem pulledBackParallel_middle (i : Fin m) (s : ℝ) :
    (p.pulledBackParallel i ⟨1/2,by norm_num⟩).point s = P.link.curve i (2*π*s) := by
  let A := p.whole.surface.annulus (p.pieces.annuli (.inr i))
  have he := p.matches_core i (2*π*s)
  change directedCircle A ((p.reparam i).angle _) = _ at he
  have inv := p.ambient.left_inv 1 ⟨zero_le_one,le_rfl⟩ (P.link.curve i (2*π*s))
  rw [← he] at inv
  cases h : A.increasing
  · change p.ambient.backward (1,((if A.increasing then A.parallelCurve ⟨1/2,by norm_num⟩ else (A.parallelCurve ⟨1/2,by norm_num⟩).reverse).reparametrize (p.reparam i)).point s) = _
    simp only [h,Bool.false_eq_true,↓reduceIte,PeriodicSpaceCurve.reparametrize,Function.comp_apply,
      PeriodicSpaceCurve.reverse,Annulus.parallelCurve]
    let u := (p.reparam i).turns s
    rw [show 1-(p.reparam i).turns s = -u+1 by dsimp [u]; ring]
    have shift := A.periodic (1/2) (by norm_num) (-u)
    change A.param (-u+1,1/2) = _ at shift
    rw [shift]
    simpa [directedCircle,h,u,AngularReparametrization.turns,neg_div] using inv
  · simpa [pulledBackParallel,A,show (p.whole.surface.annulus (p.pieces.annuli (.inr i))).increasing = true from h,
      PeriodicSpaceCurve.reparametrize,PeriodicSpaceCurve.map,SpaceIsotopy.symm,Annulus.parallelCurve,
      directedCircle,AngularReparametrization.turns] using inv

/-- Every projection computes the same integer on the pulled-back pair of
radial circles. The allowed levels include either boundary. -/
theorem hasLinkingNumber_pulledBackParallel (i : Fin m) (v w : Icc (0 : ℝ) 1) (ne : v ≠ w) :
    (p.pulledBackParallel i v).HasLinkingNumber (p.pulledBackParallel i w) (P.link.framing i) := by
  let A := p.whole.surface.annulus (p.pieces.annuli (.inr i))
  let f := A.parallelCurve v
  let g := A.parallelCurve w
  have sep : Disjoint (range f.point) (range g.point) := Annulus.disjoint_parallelCurve ne
  have val : f.HasLinkingNumber g (P.link.framing i) :=
    p.matches_framing i ▸ hasLinkingNumber_annulusWrithe p.sliced _ v w ne
  have pull {a b : PeriodicSpaceCurve} (h : a.HasLinkingNumber b (P.link.framing i))
      (hab : Disjoint (range a.point) (range b.point)) :=
    ((PeriodicSpaceCurve.LinkHomotopic.map (hab.mono (range_comp_subset_range (p.reparam i).turns a.point)
      (range_comp_subset_range (p.reparam i).turns b.point)) p.ambient.symm).hasLinkingNumber_iff _).mp
        (h.reparametrize hab (p.reparam i) (p.reparam i))
  change (((if A.increasing then f else f.reverse).reparametrize _).map _).HasLinkingNumber
    (((if A.increasing then g else g.reverse).reparametrize _).map _) _
  cases A.increasing
  · exact pull val.reverse (sep.mono (range_comp_subset_range (fun t : ℝ ↦ 1-t) f.point)
      (range_comp_subset_range (fun t : ℝ ↦ 1-t) g.point))
  · exact pull val sep

end ColoredSurgeryProjection

end Turaev94.KirbyCalculus
