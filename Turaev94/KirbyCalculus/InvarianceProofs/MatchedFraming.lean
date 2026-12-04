/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusCoordinates
public import Turaev94.KirbyCalculus.InvarianceProofs.AnnulusPushApart
public import Turaev94.KirbyCalculus.InvarianceProofs.ReversedLinking
public import Turaev94.KirbyCalculus.InvarianceProofs.TransportedFraming

/-!
# Matching the prescribed framing after slicing the framed union

Displace one copy of each chart in depth and move both circles to the common
directed boundary. The boundary parametrizations may traverse opposite ways.
Simultaneous reversal preserves the linking number, so the two computations
on the input ribbon and on the sliced blackboard annulus agree.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonGraphs KirbyCalculus Function Set Real
open scoped ContDiff

namespace RibbonGraphs.Annulus


/-- Radial level of the boundary determining the annular core direction. -/
noncomputable def directedBoundaryLevel (A : Annulus) : Icc (0 : ℝ) 1 :=
  ⟨(if A.increasing then Base.bottom else Base.top).coordinate,by cases A.increasing <;> norm_num [Base.coordinate]⟩

/-- The full angular range at the distinguished boundary. -/
theorem range_radianCircle_directedBoundaryLevel (A : Annulus) : range (A.radianCircle A.directedBoundaryLevel) = A.directedBoundary := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨u,hu,he⟩ := (A.periodic _ A.directedBoundaryLevel.property).exists_mem_Ico₀ zero_lt_one (t/(2*π))
    exact ⟨u,Ico_subset_Icc_self hu,he.symm⟩
  · rintro ⟨u,_,rfl⟩
    refine ⟨u*(2*π),?_⟩
    simp [radianCircle,directedBoundaryLevel,two_pi_pos.ne']

private theorem displaced_number {a b : PeriodicSpaceCurve} {δ : ℝ} {n : ℤ}
    (h : (a.translateDepth δ).HasLinkingNumber a n)
    (sep : Disjoint (range (a.translateDepth δ).point) (range a.point))
    (rev : Bool) (r : AngularReparametrization)
    (eq : ∀ t, a.point (if rev then -(r.angle (2*π*t)/(2*π)) else r.angle (2*π*t)/(2*π)) = b.point t) :
    (b.translateDepth δ).HasLinkingNumber b n := by
  let k (t : ℝ) := r.angle (2*π*t)/(2*π)
  have hk : ContDiff ℝ ∞ k := (r.smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  have pk (s : ℝ) : k (s+1) = k s+1 := by
    simp only [k,mul_add,mul_one,r.degree_one,add_div,div_self two_pi_pos.ne']
  cases rev with
  | false =>
    have he (s : ℝ) : a.point (k s) = b.point s := eq s
    apply (PeriodicSpaceCurve.linkHomotopic_of_degree_one sep k k hk hk pk pk
      (fun s ↦ congrArg (· + (0,δ,0)) (he s)) he).hasLinkingNumber_iff n |>.mp h
  | true =>
    have hr : Disjoint (range (a.translateDepth δ).reverse.point) (range a.reverse.point) :=
      sep.mono (by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩) (by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩)
    have he (s : ℝ) : a.reverse.point (k s) = b.point s := by
      change a.point (1-k s) = _
      rw [show 1-k s = -k s+1 by ring,a.periodic]
      exact eq s
    apply (PeriodicSpaceCurve.linkHomotopic_of_degree_one hr k k hk hk pk pk
      (fun s ↦ congrArg (· + (0,δ,0)) (he s)) he).hasLinkingNumber_iff n |>.mp h.reverse

/-- Radial parallels compute the same linking number in two charts of one
blackboard annulus with a common distinguished boundary. -/
theorem hasLinkingNumber_of_matching {A B : Annulus} (bb : B.IsBlackboard)
    (support : A.support = B.support) (boundary : A.directedBoundary = B.directedBoundary)
    (r s v w : Icc (0 : ℝ) 1) (hrs : r ≠ s) (hvw : v ≠ w) {n : ℤ}
    (h : (A.parallelCurve r).HasLinkingNumber (A.parallelCurve s) n) :
    (B.parallelCurve v).HasLinkingNumber (B.parallelCurve w) n := by
  obtain ⟨δ,hδ,off⟩ := B.exists_disjoint_depth_translates bb
  have pos : 0 < δ/2 := by positivity
  have offB (d : ℝ) (hd : 0 < d) (small : d ≤ δ/2) := off d
    (abs_pos.mpr hd.ne') (by rw [abs_of_pos hd]; linarith : |d| < δ)
  let a := A.parallelCurve A.directedBoundaryLevel
  let b := B.parallelCurve B.directedBoundaryLevel
  have ha : (a.translateDepth (δ/2)).HasLinkingNumber a n :=
    ((A.linkHomotopic_displaced_level r s A.directedBoundaryLevel hrs pos (fun d hd sm ↦ by
      rw [support]; exact offB d hd sm)).hasLinkingNumber_iff _).mp h
  apply ((B.linkHomotopic_displaced_level v w B.directedBoundaryLevel hvw pos offB).hasLinkingNumber_iff _).mpr
  obtain ⟨rev,φ,match'⟩ := (B.regularSpatialLoop B.directedBoundaryLevel).exists_reparametrization_of_range_eq
    (A.regularSpatialLoop A.directedBoundaryLevel) (B.range_radianCircle_directedBoundaryLevel.trans (boundary.symm.trans A.range_radianCircle_directedBoundaryLevel.symm))
  have sep : Disjoint (range (a.translateDepth (δ/2)).point) (range a.point) := by
    apply (offB (δ/2) pos le_rfl).mono _ ((A.range_parallelCurve_subset A.directedBoundaryLevel).trans support.le)
    rintro _ ⟨t,rfl⟩
    exact mem_image_of_mem _ (support.le (A.range_parallelCurve_subset A.directedBoundaryLevel (mem_range_self t)))
  apply displaced_number ha sep rev φ
  intro t
  have he := match' (2*π*t)
  change A.param ((if rev then -(φ.angle _) else φ.angle _)/(2*π),A.directedBoundaryLevel.val) =
    B.param ((2*π*t)/(2*π),B.directedBoundaryLevel.val) at he
  cases rev <;> simpa [parallelCurve,a,b,two_pi_pos.ne',neg_div] using he

end RibbonGraphs.Annulus

namespace KirbyCalculus

/-- The designated annulus has the prescribed writhe when its support and
directed boundary match those of the transported framed input ribbon. -/
theorem annulusWrithe_eq_framing_of_transported_chart {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (L : FramedLinkDiagram m) (i : Fin m)
    {H : ColoredRibbonSurface C [] []} {D : StandardProjection H} (d : D.SlicedProjection)
    (a : Fin H.surface.annuli) (A : Annulus) (J : SpaceIsotopy) {ε : ℝ} (pos : 0 < ε)
    (support : A.support = (H.surface.annulus a).support)
    (boundary : A.directedBoundary = (H.surface.annulus a).directedBoundary)
    (chart : ∀ u, A.param u = J.forward (1,L.ribbonStrip i (L.framing i - L.writhe i)
      (u.1,ε*(u.2-1/2)))) : annulusWrithe d a = L.framing i := by
  let r : Icc (0 : ℝ) 1 := ⟨1,by norm_num⟩
  let s : Icc (0 : ℝ) 1 := ⟨0,by norm_num⟩
  have ord : s < r := zero_lt_one (α := ℝ)
  exact (hasLinkingNumber_annulusWrithe d a r s ord.ne').unique <|
    Annulus.hasLinkingNumber_of_matching (D.annulus_blackboard a) support boundary r s r s ord.ne' ord.ne'
      (L.hasLinkingNumber_transported_strip i A J pos chart r s ord)

/-- Closed-graph generation gives a single sliced union carrying the original
graph, colors and all prescribed writhe integers simultaneously. The image of
each parametrized input core is the middle circle of the transported chart. -/
theorem SurgeryPair.exists_slicing_matching_framing {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {m : ℕ} (P : SurgeryPair C m) (color : Fin m → C)
    (generic : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (H : ColoredRibbonSurface C [] []) (D : StandardProjection H) (d : D.SlicedProjection)
      (J : SpaceIsotopy) (image retained : ColoredRibbonSurface C [] [])
      (parts : AdjoinedAnnuli retained H m) (A : Fin m → Annulus),
      Nonempty (ColoredReplacement (fun p q ↦ q = J.forward (1,p)) P.graph image) ∧
      Nonempty (ColoredMatching AmbientIsotopy.refl image retained) ∧
      ∀ i, let b := H.surface.annulus (parts.annuli (.inr i))
        (A i).IsBlackboard ∧ (A i).increasing = true ∧ (A i).support = b.support ∧ (A i).directedBoundary = b.directedBoundary ∧
        (∀ θ, directedCircle (A i) θ = J.forward (1,P.link.curve i θ)) ∧
        annulusWrithe d (parts.annuli (.inr i)) = P.link.framing i ∧
        H.annulusColor (parts.annuli (.inr i)) = color i := by
  obtain ⟨H,D,d,J,image,retained,parts,A,ε,tr,match',frame⟩ :=
    P.exists_transported_framing_charts color generic
  refine ⟨H,D,d,J,image,retained,parts,A,tr,match',fun i ↦ ?_⟩
  obtain ⟨bb,pos,inc,col,sup,bd,core,chart⟩ := frame i
  exact ⟨bb,inc,sup,bd,core,annulusWrithe_eq_framing_of_transported_chart P.link i d _ (A i) J
    pos sup bd chart,col⟩

end KirbyCalculus

end Turaev94
