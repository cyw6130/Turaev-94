/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.StripReconstruction.CutGraphSurface
public import Turaev94.RibbonGraphs.Completeness.ColoredDeformation
public import Turaev94.RibbonGraphs.StripReconstruction.HorizontalSlicing
import Turaev94.RibbonGraphs.StripReconstruction.CutStraightening
import Mathlib.Data.List.Pairwise

/-!
# Standard vertical collars at every internal cut

Use the ordered core fiber to number the intervals at a cut. After narrowing,
the outer edges are smooth functions of height in a common slab. Straightening
these intervals in the disjoint event gaps gives one relative ambient isotopy.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection.SlicedProjection

open Set Function Filter CategoryTheory
open scoped Topology ContDiff

private theorem exists_disjoint_motion {ι : Type*} [Fintype ι] (U : ι → Set ℝ)
    (disj : Pairwise (Disjoint on U)) (A : ι → AmbientIsotopy)
    (level : ∀ i t (p : Space), ((A i).forward (t,p)).2 = p.2)
    (off : ∀ i t (p : Space), p.2.2 ∉ U i → (A i).forward (t,p) = p) :
    ∃ I : AmbientIsotopy, (∀ t (p : Space), (I.forward (t,p)).2 = p.2) ∧
      (∀ i t (p : Space), p.2.2 ∈ U i → I.forward (t,p) = (A i).forward (t,p)) ∧
      ∀ t (p : Space), (∀ i, p.2.2 ∉ U i) → I.forward (t,p) = p := by
  classical
  have build (s : Finset ι) : ∃ I : AmbientIsotopy,
      (∀ t (p : Space), (I.forward (t,p)).2 = p.2) ∧
      (∀ i ∈ s, ∀ t (p : Space), p.2.2 ∈ U i → I.forward (t,p) = (A i).forward (t,p)) ∧
      ∀ t (p : Space), (∀ i ∈ s, p.2.2 ∉ U i) → I.forward (t,p) = p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨AmbientIsotopy.refl,fun _ _ ↦ rfl,by simp,fun _ _ _ ↦ rfl⟩
    | insert j s hj ih =>
      obtain ⟨J,keep,atSlab,away⟩ := ih
      refine ⟨J.trans (A j),fun t p ↦ (level j t _).trans (keep t p),?_,?_⟩
      · intro i hi t p hp
        change (A j).forward (t,J.forward (t,p)) = _
        rcases Finset.mem_insert.mp hi with rfl | hs
        · rw [away t p (fun k hk ↦ disjoint_left.mp (disj (i := i) (j := k)
              (fun e ↦ hj (e.symm ▸ hk))) hp)]
        · have hz : (J.forward (t,p)).2.2 ∉ U j := (keep t p) ▸
            disjoint_left.mp (disj (i := i) (j := j) (fun e ↦ hj (e ▸ hs))) hp
          rw [off j t _ hz,atSlab i hs t p hp]
      · intro t p hp
        change (A j).forward (t,J.forward (t,p)) = p
        rw [away t p (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)),off j t p (hp j (Finset.mem_insert_self ..))]
  simpa only [Finset.mem_univ,forall_const] using build Finset.univ

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

private theorem exists_branch_equiv (d : D.SlicedProjection) (i : d.CutIndex) :
    ∃ (n : ℕ) (e : Fin n ≃ d.CutBranch i), StrictMono (fun j ↦ (G.surface.location (e j).val).1) := by
  obtain ⟨L⟩ := d.nonempty_cutContext_cutHeight i
  let f (j : Fin L.points.length) : d.CutBranch i :=
    ⟨L.points.get j,((L.complete _).mp (List.get_mem _ _)).1⟩
  have mono : StrictMono (fun j ↦ (G.surface.location (f j).val).1) := fun _ _ lt ↦ L.ordered.rel_get_of_lt lt
  have bij : Bijective f := by
    refine ⟨fun a b eq ↦ mono.injective (congrArg (fun p : d.CutBranch i ↦ (G.surface.location p.val).1) eq),?_⟩
    intro p
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp ((L.complete p.val).mpr ⟨p.property,trivial⟩)
    exact ⟨j,Subtype.ext eq⟩
  exact ⟨_,Equiv.ofBijective f bij,mono⟩

private theorem smooth_interval_ends {f g : ℝ → ℝ} {z : ℝ}
    (sf : ContDiffAt ℝ ∞ f z) (sg : ContDiffAt ℝ ∞ g z) (ne : f z ≠ g z) :
    ContDiffAt ℝ ∞ (fun t ↦ min (f t) (g t)) z ∧ ContDiffAt ℝ ∞ (fun t ↦ max (f t) (g t)) z := by
  rcases ne.lt_or_gt with h | h
  · have ev := (show ∀ᶠ t in 𝓝 z, f t < g t from sf.continuousAt.eventually_lt sg.continuousAt h)
    exact ⟨sf.congr_of_eventuallyEq (ev.mono (fun _ ht ↦ min_eq_left ht.le)),
      sg.congr_of_eventuallyEq (ev.mono (fun _ ht ↦ max_eq_right ht.le))⟩
  · have ev := sg.continuousAt.eventually_lt sf.continuousAt h
    exact ⟨sg.congr_of_eventuallyEq (ev.mono (fun _ ht ↦ min_eq_right ht.le)),
      sf.congr_of_eventuallyEq (ev.mono (fun _ ht ↦ max_eq_left ht.le))⟩

/-- The whole horizontal section in a common collar of each internal cut is the union
of the standard intervals, numbered by the original core fiber in increasing order.
The resulting colored surface is relatively ambient isotopic to the given surface. -/
theorem exists_isotopic_standard_cut_collars (d : D.SlicedProjection) :
    ∃ (b : DepthTranslation) (E : StandardProjection (b.lift G)) (W : WidthContraction)
      (n : (W.projection 1 (b.lift G) E).SlicedProjection)
      (I : AmbientIsotopy) (collars : I.Collared) (η : ℝ) (N : d.CutIndex → ℕ)
      (e : (i : d.CutIndex) → Fin (N i) ≃ d.CutBranch i),
      let H := I.mapColoredSurface (W.graph 1 (b.lift G)) collars
      n.readWord = d.readWord ∧ AmbientIsotopic G H ∧ 0 < η ∧
      (∀ t z, ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ ∀ x y, I.forward (t,x,y,z) = (ψ x,y,z)) ∧
      (∀ p : Space, (∀ i, p.2.2 ∉ d.cutGap i) → I.endpoint =ᶠ[𝓝 p] id) ∧
      ∀ i, StrictMono (fun j ↦ (G.surface.location (e i j).val).1) ∧
        ∀ z, |z-d.cutHeight i| ≤ η →
          {q ∈ H.surface.support | q.2.2 = z} = ⋃ j : Fin (N i), standardInterval j z := by
  classical
  obtain ⟨b,E,W,n,ε,x,iso,word,pos,sections⟩ := d.exists_isotopic_sliced_ordered_cut_graphs
  let K := W.graph 1 (b.lift G)
  choose N e sorted using d.exists_branch_equiv
  have radius (i : d.CutIndex) : ∃ δ > 0, Metric.closedBall (d.cutHeight i) δ ⊆ d.cutGap i := by
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds (d.cutHeight_mem_cutGap i))
    exact ⟨r/2,half_pos hr,(Metric.closedBall_subset_ball (half_lt_self hr)).trans sub⟩
  choose r hr sub using radius
  obtain ⟨a,ha,bound⟩ := (finite_range r).isCompact.exists_forall_le' continuous_id.continuousOn
    (by rintro _ ⟨i,rfl⟩; exact hr i)
  let δ := min a ε / 2
  have hδ : 0 < δ := half_pos (lt_min ha pos)
  have small : δ ≤ ε := (half_lt_self (lt_min ha pos)).le.trans (min_le_right ..)
  have gap (i) {z : ℝ} (hz : |z-d.cutHeight i| ≤ 2*δ) : z ∈ d.cutGap i := by
    apply sub i
    rw [Metric.mem_closedBall,Real.dist_eq]
    have eq : 2*δ = min a ε := by dsimp only [δ]; ring
    exact ((hz.trans_eq eq).trans (min_le_left ..)).trans (bound _ (mem_range_self i))
  have ends (i) : 0 < d.cutHeight i - 2*δ ∧ d.cutHeight i + 2*δ < 1 := by
    constructor
    · apply (d.cutGap_subset_interior i (gap i (z := d.cutHeight i - 2*δ) ?_)).1
      rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
    · apply (d.cutGap_subset_interior i (gap i (z := d.cutHeight i + 2*δ) ?_)).2
      rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  let X (i) (j : Fin (N i)) (u z : ℝ) := x i (e i j) (u,z)
  let lo (i) (j : Fin (N i)) (z : ℝ) := min (X i j 0 z) (X i j 1 z)
  let hi (i) (j : Fin (N i)) (z : ℝ) := max (X i j 0 z) (X i j 1 z)
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have motion (i) := exists_horizontal_isotopy_standardIntervals (c := d.cutHeight i) hδ
    (by linarith only [(ends i).1,hδ]) (by linarith only [(ends i).2,hδ]) (lo i) (hi i)
  have make (i : d.CutIndex) : ∃ (I : AmbientIsotopy) (ψ : ℝ → ℝ → ℝ → ℝ),
      (∀ t (p : Space), I.forward (t,p) = (ψ t p.2.2 p.1,p.2)) ∧
      (∀ t z, StrictMono (ψ t z)) ∧ (∀ t z x, δ ≤ |z-d.cutHeight i| → ψ t z x = x) ∧
      ∀ j z, |z-d.cutHeight i| ≤ δ/2 →
        I.endpoint '' ((fun y : ℝ ↦ (y,0,z)) '' Icc (lo i j z) (hi i j z)) = standardInterval j z := by
    apply motion i
    · intro j z hz
      have h := sections i z (hz.trans small)
      have edge (u) (hu : u ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ (X i j u) z :=
        (h.1 _ _ hu).comp z (contDiffAt_const.prodMk contDiffAt_id)
      exact smooth_interval_ends (edge 0 zero) (edge 1 one) (fun eq ↦ zero_ne_one (h.2.2.1 _ zero one eq))
    · intro j z hz
      exact min_lt_max.mpr (fun eq ↦ zero_ne_one ((sections i z (hz.trans small)).2.2.1 _ zero one eq))
    · intro j k lt z hz
      have sep := (sections i z (hz.trans small)).2.2.2 _ _ (sorted i lt)
      exact max_lt (lt_min (sep 0 zero 0 zero) (sep 0 zero 1 one))
        (lt_min (sep 1 one 0 zero) (sep 1 one 1 one))
  choose A ψ move mono off hit using make
  let U (i) : Set ℝ := Metric.ball (d.cutHeight i) δ
  have outside (i) (t : ℝ) (p : Space) (hp : p.2.2 ∉ U i) : (A i).forward (t,p) = p := by
    rw [move,off]
    simpa only [U,Metric.mem_ball,Real.dist_eq,not_lt] using hp
  have disj : Pairwise (Disjoint on U) := by
    intro i j ne
    apply (d.pairwise_disjoint_cutGap ne).mono
    all_goals
      intro z hz
      change dist z _ < δ at hz
      rw [Real.dist_eq] at hz
      exact gap _ (hz.le.trans (by linarith only [hδ]))
  obtain ⟨I,levels,localEq,away⟩ := exists_disjoint_motion U disj A
    (fun i t p ↦ by rw [move]) outside
  have collars : I.Collared := by
    refine ⟨δ,hδ,fun p hp ↦ away 1 p (fun i hin ↦ ?_)⟩
    change dist p.2.2 _ < δ at hin
    rw [Real.dist_eq,abs_lt] at hin
    rcases hp with h | h
    · linarith only [hin.1,(ends i).1,h]
    · linarith only [hin.2,(ends i).2,h]
  let H := I.mapColoredSurface K collars
  have horizontal (t z : ℝ) : ∃ f : ℝ → ℝ, StrictMono f ∧ ∀ x y, I.forward (t,x,y,z) = (f x,y,z) := by
    by_cases inside : ∃ i, z ∈ U i
    · obtain ⟨i,hi⟩ := inside
      exact ⟨ψ i t z,mono i t z,fun x y ↦ (localEq i t (x,y,z) hi).trans (move i t _)⟩
    · exact ⟨id,strictMono_id,fun x y ↦ away t (x,y,z) (fun i hi ↦ inside ⟨i,hi⟩)⟩
  have stationary (p : Space) (outside : ∀ i, p.2.2 ∉ d.cutGap i) : I.endpoint =ᶠ[𝓝 p] id := by
    have far (i : d.CutIndex) : ∀ᶠ q : Space in 𝓝 p, δ < |q.2.2-d.cutHeight i| := by
      have h : 2*δ < |p.2.2-d.cutHeight i| := lt_of_not_ge (fun hz ↦ outside i (gap i hz))
      have cont : Continuous (fun q : Space ↦ |q.2.2-d.cutHeight i|) :=
        ((continuous_snd.comp continuous_snd).sub continuous_const).abs
      exact cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (lt_trans (by linarith only [hδ]) h))
    filter_upwards [eventually_all.mpr far] with q hq
    exact away 1 q (fun i hi ↦ (hq i).not_gt (Real.dist_eq q.2.2 _ ▸ Metric.mem_ball.mp hi))
  refine ⟨b,E,W,n,I,collars,δ/2,N,e,word,ambientIsotopic_equivalence.trans iso
    (I.ambientIsotopic_mapColoredSurface K collars),half_pos hδ,horizontal,stationary,
    fun i ↦ ⟨sorted i,fun z hz ↦ ?_⟩⟩
  have dom : z ∈ U i := Metric.mem_ball.mpr (Real.dist_eq z (d.cutHeight i) ▸ hz.trans_lt (half_lt_self hδ))
  have raw := sections i z (hz.trans ((half_lt_self hδ).le.trans small))
  let line (y : ℝ) : Space := (y,0,z)
  have section_eq : {q ∈ H.surface.support | q.2.2 = z} =
      (A i).endpoint '' {q ∈ K.surface.support | q.2.2 = z} := by
    change {q ∈ (I.mapPieces K.surface).support | q.2.2 = z} = _
    rw [I.mapPieces_support]
    ext y
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,he⟩
      have pz := (congrArg Prod.snd (levels 1 p)).symm.trans he
      exact ⟨p,⟨hp,pz⟩,(localEq i 1 p (pz ▸ dom)).symm⟩
    · rintro ⟨p,⟨hp,pz⟩,rfl⟩
      have same := localEq i 1 p (pz ▸ dom)
      exact ⟨⟨p,hp,same⟩,(congrArg (fun q : Space ↦ q.2.2) same).symm.trans ((congrArg Prod.snd (levels 1 p)).trans pz)⟩
  rw [section_eq,raw.2.1,← (e i).surjective.iUnion_comp,image_iUnion]
  apply iUnion_congr
  intro j
  let f (u : ℝ) := X i j u z
  have cont : ContinuousOn f (Icc 0 1) := fun u hu ↦
    ((raw.1 (e i j) u hu).continuousAt.comp (f := fun w : ℝ ↦ (w,z))
      (show ContinuousAt (fun w : ℝ ↦ (w,z)) u from continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have interval : f '' Icc 0 1 = Icc (lo i j z) (hi i j z) := by
    rcases cont.strictMonoOn_of_injOn_Icc' zero_le_one (raw.2.2.1 _) with inc | dec
    · have le := inc.monotoneOn zero one zero_le_one
      exact (cont.image_Icc_of_monotoneOn zero_le_one inc.monotoneOn).trans
        (congrArg₂ Icc (min_eq_left le).symm (max_eq_right le).symm)
    · have le := dec.antitoneOn zero one zero_le_one
      exact (cont.image_Icc_of_antitoneOn zero_le_one dec.antitoneOn).trans
        (congrArg₂ Icc (min_eq_right le).symm (max_eq_left le).symm)
  change (A i).endpoint '' ((line ∘ f) '' Icc 0 1) = _
  rw [image_comp,interval]
  exact hit i j z hz

/-- A single representative has both the original literal read word and product
collars at all the original internal cut heights. -/
theorem exists_sliced_standard_cut_collars (d : D.SlicedProjection) :
    ∃ (H : ColoredRibbonSurface C s t) (P : StandardProjection H) (v : P.SlicedProjection)
      (η : ℝ) (N : d.CutIndex → ℕ) (e : (i : d.CutIndex) → Fin (N i) ≃ d.CutBranch i),
      v.readWord = d.readWord ∧ v.eventExtents = d.eventExtents ∧ AmbientIsotopic G H ∧ 0 < η ∧
        ∀ i, StrictMono (fun j ↦ (G.surface.location (e i j).val).1) ∧
          ∀ z, |z-d.cutHeight i| ≤ η →
            {p ∈ H.surface.support | p.2.2 = z} = ⋃ j : Fin (N i), standardInterval j z := by
  obtain ⟨b,E,W,n,I,c,η,N,e,word,iso,pos,hor,away,sections⟩ :=
    d.exists_isotopic_standard_cut_collars
  obtain ⟨P,v,read,extents⟩ := I.exists_slicing_of_horizontal c n (hor 1) (by
    intro event occurs p level
    obtain ⟨a,rfl⟩ := (W.events 1 (b.lift G)).surjective event
    obtain ⟨a,rfl⟩ := (b.eventEquiv G).surjective a
    have original := (b.event_occurs G a).mp ((W.event_occurs 1 (b.lift G) _).mp occurs)
    rw [W.event_lower,W.event_upper,b.event_lower G D E,b.event_upper G D E] at level
    exact away p fun i hi ↦ d.not_mem_event_interval_of_mem_cutGap i hi a original level)
  let events := (b.eventEquiv G).trans (W.events 1 (b.lift G))
  have same := d.eventExtents_eq_of_event_equiv n events (fun a ↦
    (W.event_occurs 1 (b.lift G) _).trans (b.event_occurs G a)) (fun a ↦
    ⟨(W.event_lower 1 (b.lift G) E _).trans (b.event_lower G D E a),
     (W.event_upper 1 (b.lift G) E _).trans (b.event_upper G D E a)⟩)
  exact ⟨_,P,v,η,N,e,read.trans word,extents.trans same,iso,pos,sections⟩

end Turaev94.RibbonGraphs.StandardProjection.SlicedProjection
