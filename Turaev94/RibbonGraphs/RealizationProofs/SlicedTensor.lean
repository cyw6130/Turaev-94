/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedPadding
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedBoundary

/-!
# A complete sliced realization of a horizontal tensor

Compress the right events into the top collar of the left diagram so every
left event sees the right input colors, and every right event sees the left
output colors. These actual ordered horizontal slices read the tensor word.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection SlicedDiagram HeightShift
open scoped Topology

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {K : ColoredRibbonSurface C (s++u) (t++v)} {D : StandardProjection G} {E : StandardProjection H}

theorem Juxtaposition.exists_tensor_slicing (T : Juxtaposition G H K) (P : StandardProjection K)
    (hl : SameCoreHeights (T.bands ∘ Sum.inl) (T.annuli ∘ Sum.inl)) (hr : SameCoreHeights (T.bands ∘ Sum.inr) (T.annuli ∘ Sum.inr))
    (d : SlicedProjection D) (e : SlicedProjection E)
    (sep : ∀ a : Event G, a.Occurs → ∀ b : Event H, b.Occurs → a.upper D < b.lower E)
    (lo : ∀ a : Event G, a.Occurs → ∃ U : CutContext H (a.center D) univ, U.colors = u)
    (hi : ∀ b : Event H, b.Occurs → ∃ U : CutContext G (b.center E) univ, U.colors = t) :
    ∃ n : SlicedProjection P, WordEquiv false n.readWord (d.readWord.tensor e.readWord) := by
  obtain ⟨l,le,lw⟩ := Slices.exists_padded (P := P) [] u T.leftEvent (fun S ↦ by
    obtain ⟨U,hu⟩ := lo _ S.feature.occurs
    obtain ⟨M,ev,read,left,right⟩ := T.exists_left_slice D P hl S U
    exact ⟨M,ev,read,left,right.trans (congrArg (S.rightContext.colors ++ ·) hu)⟩) d.slices
  obtain ⟨r,re,rw'⟩ := Slices.exists_padded (P := P) t [] T.rightEvent (fun S ↦ by
    obtain ⟨U,hu⟩ := hi _ S.feature.occurs
    obtain ⟨M,ev,read,left,right⟩ := T.exists_right_slice E P hr S U
    exact ⟨M,ev,read,left.trans (congrArg (· ++ S.leftContext.colors) hu),right.trans (List.append_nil _).symm⟩) e.slices
  let b := r.castBoundary (List.append_nil _) (List.append_nil _)
  have be : b.events = e.slices.events.map T.rightEvent := (Slices.events_castBoundary ..).trans re
  have left := T.left.event_levels D P (T.left.coupon_levels D P)
  have right := T.right.event_levels E P (T.right.coupon_levels E P)
  have con : Consecutive l b := by
    constructor
    · intro a ha
      rw [le,be]
      rcases T.occurs_cases hl hr ha with ⟨a,rfl,h⟩|⟨a,rfl,h⟩
      · exact .inl (List.mem_map_of_mem ((d.complete a).mpr h))
      · exact .inr (List.mem_map_of_mem ((e.complete a).mpr h))
    · rw [le,List.pairwise_map]
      exact d.ordered.imp fun {a b} hab ↦ (left a).2.symm ▸ (left b).1.symm ▸ hab
    · rw [be,List.pairwise_map]
      exact e.ordered.imp fun {a b} hab ↦ (right a).2.symm ▸ (right b).1.symm ▸ hab
    · intro a ha c hc
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (le ▸ ha)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (be ▸ hc)
      exact (left x).2.symm ▸ (right y).1.symm ▸ sep _ ((d.complete _).mp hx) _ ((e.complete _).mp hy)
  have hg := T.generic_of_separated hl hr D E P d.generic e.generic left right sep
  refine ⟨con.slicing hg,(l.append_readWord b).trans ?_⟩
  have lf := lw.trans (.tensor (.tensorUnitLeft _) (.refl _))
  have rf := (Slices.related_castBoundary r (List.append_nil _) (List.append_nil _)).trans
    ((Related.mk rw').trans (related_right_unit _))
  exact (WordEquiv.comp lf rf.equiv).trans ((WordEquiv.interchange d.readWord (.id t) (.id u) e.readWord).symm.trans
    (.tensor (.compId _) (.idComp _)))

theorem StandardProjection.Event.center_mem_extent (D : StandardProjection G) (e : Event G) :
    e.center D ∈ Icc (e.lower D) (e.upper D) := by
  cases e with
  | coupon q =>
    dsimp only [Event.center,Event.lower,Event.upper]
    exact ⟨by linarith [(D.frame q).height_pos],by linarith [(D.frame q).height_pos]⟩
  | minimum _ | maximum _ | crossing _ _ => simp [Event.center,Event.lower,Event.upper]

private theorem boundary_collar (D : StandardProjection G) (h : D.IsGeneric) (side : Base) :
    ∃ δ > 0, ∀ z ∈ Icc (0 : ℝ) 1, |z-side.coordinate| < δ →
      ∃ U : CutContext G z univ, U.colors = side.boundaryValue s t := by
  obtain ⟨δ,hd,he⟩ := Metric.mem_nhdsWithin_iff.mp (eventually_exists_cut_of_generic G D h side)
  exact ⟨δ,hd,fun z hz h' ↦ he ⟨h',hz⟩⟩

/-- The juxtaposition of a left diagram and an isotopic right diagram has a
complete geometric slicing reading the tensor, even with coupon relations disabled. -/
theorem StandardProjection.SlicedProjection.exists_tensor (d : SlicedProjection D) (e : SlicedProjection E) :
    ∃ (I : Deformation) (K : ColoredRibbonSurface C (s++u) (t++v)) (P : StandardProjection K)
      (n : SlicedProjection P), AmbientIsotopic H (I.graph H) ∧ IsJuxtaposition G (I.graph H) K ∧
      WordEquiv false n.readWord (d.readWord.tensor e.readWord) := by
  obtain ⟨δ,hd,hL⟩ := boundary_collar D d.generic .top
  obtain ⟨ε,he,hR⟩ := boundary_collar E e.generic .bottom
  obtain ⟨I,f,word,_,before,after⟩ := d.exists_separating_deformation e (start := ε) (finish := 1-δ) he (by linarith)
  let F := I.projection H E
  obtain ⟨Q,L,R,hl,hr⟩ := exists_coupon_preserving_placement D F
  let P := Q.projection D F L R hl hr
  have hzero : I.heightMap 0 = 0 := by
    have eq := (I.endpoint_eq (0,0,0)).symm.trans (I.fixed 1 ⟨zero_le_one,le_rfl⟩ (0,0,0) (.inl rfl))
    exact congrArg (fun p : Space ↦ p.2.2) eq
  have hone : I.heightMap 1 = 1 := by
    have eq := (I.endpoint_eq (0,0,1)).symm.trans (I.fixed 1 ⟨zero_le_one,le_rfl⟩ (0,0,1) (.inr rfl))
    exact congrArg (fun p : Space ↦ p.2.2) eq
  have lo (a : Event G) (ha : a.Occurs) : ∃ U : CutContext (I.graph H) (a.center D) univ, U.colors = u := by
    have ha' := a.heights_interior D ha
    have cm := a.center_mem_extent D
    have mem : a.center D ∈ Icc 0 1 := ⟨ha'.1.1.le.trans cm.1,cm.2.trans ha'.2.2.le⟩
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc zero_le_one I.smooth_heightMap.continuous.continuousOn
      (show a.center D ∈ Icc (I.heightMap 0) (I.heightMap 1) by rw [hzero,hone]; exact mem)
    have lt := I.strictMono.lt_iff_lt.mp (eq.symm ▸ cm.2.trans_lt (before a ha))
    obtain ⟨U,hU⟩ := hR z hz (by simpa only [Base.coordinate,sub_zero,abs_of_nonneg hz.1] using lt)
    exact ⟨Deformation.castCut eq rfl (I.cut H U),(Deformation.castCut_colors eq rfl _).trans ((I.cut_colors H U).trans hU)⟩
  have hi (b : Event (I.graph H)) (hb : b.Occurs) : ∃ U : CutContext G (b.center F) univ, U.colors = t := by
    have hb' := b.heights_interior F hb
    have cm := b.center_mem_extent F
    have mem : b.center F ∈ Icc 0 1 := ⟨hb'.1.1.le.trans cm.1,cm.2.trans hb'.2.2.le⟩
    apply hL _ mem
    change |b.center F-1| < δ
    rw [abs_of_nonpos (sub_nonpos.mpr mem.2)]
    linarith [(after b hb).1.trans_le cm.1]
  obtain ⟨n,hn⟩ := Q.juxtaposition.exists_tensor_slicing P Q.sameCoreHeights_left Q.sameCoreHeights_right d f
    (fun a ha b hb ↦ (after b hb).2 a ha) lo hi
  exact ⟨I,Q.coloredSurface,P,n,I.ambientIsotopic_mapColoredSurface H I.collared,⟨Q.juxtaposition⟩,word ▸ hn⟩

/-- Graph realizations are closed under the horizontal tensor. -/
theorem _root_.Turaev94.RibbonWord.Realizes.exists_tensor {f : RibbonWord s t} {g : RibbonWord u v}
    {A : RibbonGraphHom C s t} {B : RibbonGraphHom C u v} (hf : f.Realizes A) (hg : g.Realizes B) :
    ∃ K, (f.tensor g).Realizes K := by
  obtain ⟨_,_,d,_,hd⟩ := hf
  obtain ⟨_,_,e,_,he⟩ := hg
  obtain ⟨_,J,P,n,_,_,h⟩ := d.exists_tensor e
  exact ⟨J.isotopyClass,J,P,n,rfl,h.allow_coupons.trans (.tensor hd he)⟩

end

end Turaev94.RibbonGraphs
