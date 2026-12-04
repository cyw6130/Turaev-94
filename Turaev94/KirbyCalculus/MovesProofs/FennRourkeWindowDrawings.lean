/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowSelfLinking
public import Turaev94.KirbyCalculus.MovesProofs.FennRourkeWindowTransport
import all Turaev94.KirbyCalculus.MovesProofs.FennRourkeSeparated
public import Turaev94.KirbyCalculus.InvarianceProofs.ProjectionNeighborhoods
import all Turaev94.KirbyCalculus.InvarianceProofs.ProjectionNeighborhoods

/-!
# Surgery drawings of the framed Fenn–Rourke replacement

Choose the framed annuli on both sides together, in the coordinates of the
cylinder. A closed slicing of either pair can be equipped with an ambient
motion that carries these entire annular charts to its directed surgery
pieces. The choices of charts precede all choices of surgery colors.
-/

@[expose] public section

namespace Turaev94.KirbyCalculus

open CategoryTheory RibbonGraphs Real Set Function Filter Topology

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {m : ℕ} {P : SurgeryPair C m} {Q : SurgeryPair C (m+1)}

/-- Disjoint annular charts on the directed cores of a surgery pair, with
their absolute framings and in the original coordinates of the pair. -/
structure SurgeryPair.FramedAnnuli (P : SurgeryPair C m) where
  annulus : Fin m → Annulus
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (annulus i).support (annulus j).support
  disjoint_graph : ∀ i, Disjoint (annulus i).support P.graph.surface.support
  increasing : ∀ i, (annulus i).increasing = true
  core : ∀ i t, (annulus i).param (t/(2*π),1/2) = P.link.curve i t
  linking : ∀ i, ((annulus i).parallelCurve 1).HasLinkingNumber
    ((annulus i).parallelCurve 0) (P.link.framing i)

namespace SurgeryPair.FramedAnnuli

private theorem exists_straightening (A : P.FramedAnnuli) :
    ∃ δ : Fin m → ℝ, (∀ i, 0 < δ i) ∧ ∀ ε : Fin m → ℝ, (∀ i, 0 < ε i ∧ ε i ≤ δ i) →
      ∃ J : SpaceIsotopy, (∀ x ∈ P.graph.surface.support, J.forward (1,x) = x) ∧
        ∀ i u, u ∈ unitSquare → J.forward (1,(A.annulus i).param u) =
          P.link.ribbonStrip i (P.link.framing i - P.link.writhe i) (u.1,ε i*(u.2-1/2)) := by
  have nh : Pairwise fun i j ↦ Disjoint (𝓝ˢ (A.annulus i).support) (𝓝ˢ (A.annulus j).support) :=
    fun i j ne ↦ disjoint_nhdsSet_nhdsSet (A.annulus i).isCompact_support.isClosed
      (A.annulus j).isCompact_support.isClosed (A.pairwise_disjoint ne)
  obtain ⟨V,nb,sep⟩ := nh.exists_mem_filter_basis_of_disjoint (fun i ↦ hasBasis_nhdsSet _)
  let U i := V i ∩ P.graph.surface.supportᶜ
  have op i : IsOpen (U i) := (nb i).1.inter P.graph.surface.isCompact.isClosed.isOpen_compl
  have sub i : (A.annulus i).support ⊆ U i := subset_inter (nb i).2 (disjoint_left.mp (A.disjoint_graph i))
  have core i s : (A.annulus i).param (s,1/2) = P.link.curve i (2*π*s) := by
    simpa only [mul_div_cancel_left₀ s two_pi_pos.ne'] using A.core i (2*π*s)
  choose δ pos straight using fun i ↦
    P.link.exists_isotopy_to_framed_strip i _ (core i) (A.linking i) (op i) (sub i)
  refine ⟨δ,pos,fun ε bounds ↦ ?_⟩
  choose L fix act using fun i ↦ straight i (ε i) (bounds i).1 (bounds i).2
  obtain ⟨J,out,active⟩ := SpaceIsotopy.exists_of_pairwise_disjoint_motions
    (fun i j ne ↦ (sep ne).mono (inter_subset_left (t := P.graph.surface.supportᶜ)) inter_subset_left) L fix
  exact ⟨J,fun x hx ↦ out x (fun h ↦ by obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hi.2 hx),
    fun i u hu ↦ (active i _ (sub i ⟨u,hu,rfl⟩)).trans (act i u hu)⟩

/-- Any slicing of the pair can use a motion carrying the specified annuli
pointwise onto its aligned surgery charts. The drawing and its colors are
preserved when changing the motion. -/
theorem exists_projection_aligning (A : P.FramedAnnuli) {color : Fin m → C}
    (p : ColoredSurgeryProjection P color) :
    ∃ q : ColoredSurgeryProjection P color, q.whole = p.whole ∧
      ∀ i u, u ∈ unitSquare → q.ambient.forward (1,(A.annulus i).param u) = (q.alignedAnnulus i).param u := by
  obtain ⟨d,hd,first⟩ := A.exists_straightening
  obtain ⟨e,he,second⟩ := p.exists_uniform_straightening
  let ε i := min (d i) (e i)
  have pos i : 0 < ε i := lt_min (hd i) (he i)
  obtain ⟨L,old,act⟩ := first ε (fun i ↦ ⟨pos i,min_le_left ..⟩)
  obtain ⟨R,old',act'⟩ := second ε (fun i ↦ ⟨pos i,min_le_right ..⟩)
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  let J := (L.trans R.symm).trans p.ambient
  have agree x (hx : x ∈ P.graph.surface.support) : J.forward (1,x) = p.ambient.forward (1,x) := by
    change p.ambient.forward (1,R.backward (1,L.forward (1,x))) = _
    rw [old x hx,← old' x hx,R.left_inv 1 ht,old' x hx]
  have actJ i u (hu : u ∈ unitSquare) :
      J.forward (1,(A.annulus i).param u) = (p.alignedAnnulus i).param u := by
    change p.ambient.forward (1,R.backward (1,L.forward _)) = _
    rw [act i u hu,← act' i u hu,R.left_inv 1 ht]
    exact p.ambient.right_inv 1 ht _
  have onCore i t : J.forward (1,P.link.curve i t) = p.ambient.forward (1,P.link.curve i t) := by
    refine eq_of_periodic_ico (f := fun s ↦ J.forward (1,P.link.curve i s))
      (g := fun s ↦ p.ambient.forward (1,P.link.curve i s)) (fun s ↦ congrArg (fun x ↦ J.forward (1,x)) (P.link.periodic_curve i s))
      (fun s ↦ congrArg (fun x ↦ p.ambient.forward (1,x)) (P.link.periodic_curve i s)) ?_ t
    intro s
    let u : ℝ × ℝ := (s.val/(2*π),1/2)
    have hu : u ∈ unitSquare := ⟨⟨div_nonneg s.property.1 two_pi_pos.le,
      (div_le_one two_pi_pos).mpr s.property.2.le⟩,by constructor <;> norm_num [u]⟩
    have mid := p.pulledBackAnnulus_core i u.1
    have ht' : 2*π*u.1 = s.val := by dsimp [u]; field_simp
    rw [ht'] at mid
    have raw := A.core i s.val
    rw [← raw,actJ i u hu,raw]
    exact (p.ambient.right_inv 1 ht ((p.alignedAnnulus i).param u)).symm.trans
      (congrArg (fun x ↦ p.ambient.forward (1,x)) mid)
  let transport : ColoredReplacement (fun x y ↦ y = J.forward (1,x)) P.graph p.image :=
    { p.transport with
      band_patch := fun i u hu ↦ (p.transport.band_patch i u hu).trans
        (agree _ (.inl (.inl (mem_iUnion.mpr ⟨i,u,hu,rfl⟩)))).symm
      annulus_patch := fun i u hu ↦ (p.transport.annulus_patch i u hu).trans
        (agree _ (.inl (.inr (mem_iUnion.mpr ⟨i,u,hu,rfl⟩)))).symm
      coupon_patch := fun i u hu ↦ (p.transport.coupon_patch i u hu).trans
        (agree _ (.inr (mem_iUnion.mpr ⟨i,u,hu,rfl⟩))).symm }
  exact ⟨{ p with ambient := J, transport, matches_core := fun i t ↦ (p.matches_core i t).trans (onCore i t).symm },
    rfl,actJ⟩

end SurgeryPair.FramedAnnuli

namespace FennRourkeInsertion

/-- The two framed surgery neighborhoods agree on the exterior and differ
by the cylinder rotation on its interior. All old components have the
blackboard normal there, including components that pass through repeatedly. -/
theorem exists_framedAnnuli_replacing (h : FennRourkeInsertion P Q) :
    ∃ (A : P.FramedAnnuli) (B : Q.FramedAnnuli) (ε : Fin m → ℝ),
      (B.annulus (h.components 0)).support ⊆ interior h.cylinder.window ∧
      ∀ i, 0 < ε i ∧
        (∀ u ∈ unitSquare, h.cylinder.replaces ((A.annulus i).param u)
          ((B.annulus (h.components i.succ)).param u)) ∧
        ∀ t, P.link.curve i t ∈ h.cylinder.window → ∀ y : ℝ,
          (A.annulus i).param (t/(2*π),y) = P.link.curve i t + (ε i*(y-1/2)) •
            (-(deriv (P.link.plane i) t).im / ‖deriv (P.link.plane i) t‖,0,
              (deriv (P.link.plane i) t).re / ‖deriv (P.link.plane i) t‖) := by
  obtain ⟨A,B,M,ε,disA,disB,incM,graphM,subM,coreM,lkM,data⟩ := h.exists_annuli_replacing_in_window
  choose pos incA incB graphA graphB away core lk inner replace chart using data
  let a : P.FramedAnnuli := ⟨A,disA,graphA,incA,fun i t ↦ (core i t).1,lk⟩
  let b (j : Fin (m+1)) : Annulus := Fin.cases M B (h.components.symm j)
  have zero : b (h.components 0) = M := by simp [b]
  have succ (i : Fin m) : b (h.components i.succ) = B i := by simp [b]
  have dis : Pairwise fun i j ↦ Disjoint (b i).support (b j).support := by
    rintro i j
    obtain ⟨i,rfl⟩ := h.components.surjective i
    obtain ⟨j,rfl⟩ := h.components.surjective j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun ne ↦ (ne rfl).elim
    · intro _
      simpa only [zero,succ] using (away _).symm
    · intro _
      simpa only [zero,succ] using away _
    · intro ne
      rw [succ,succ]
      exact disB (fun eq ↦ ne (congrArg (fun k ↦ h.components k.succ) eq))
  let after : Q.FramedAnnuli :=
    { annulus := b
      pairwise_disjoint := dis
      disjoint_graph := by
        intro j
        obtain ⟨j,rfl⟩ := h.components.surjective j
        exact Fin.cases (zero ▸ graphM) (fun i ↦ succ i ▸ graphB i) j
      increasing := by
        intro j
        obtain ⟨j,rfl⟩ := h.components.surjective j
        exact Fin.cases (zero ▸ incM) (fun i ↦ succ i ▸ incB i) j
      core := by
        intro j
        obtain ⟨j,rfl⟩ := h.components.surjective j
        cases j using Fin.cases with
        | zero =>
          rw [zero]
          exact fun t ↦ by simpa [directedCircle,incM] using (coreM t).trans (h.meridian_curve t).symm
        | succ i => exact succ i ▸ fun t ↦ (core i t).2
      linking := by
        intro j
        obtain ⟨j,rfl⟩ := h.components.surjective j
        cases j using Fin.cases with
        | zero => simpa only [zero,h.meridian_framing] using lkM
        | succ i =>
          rw [succ]
          exact h.hasLinkingNumber_turned_annulus i (A i) (B i) (fun t ↦ (core i t).1)
            (fun t ↦ (core i t).2) (lk i) (inner i) (replace i) (chart i) }
  refine ⟨a,after,ε,?_,fun i ↦ ⟨pos i,?_,chart i⟩⟩
  · simpa only [after,zero] using subM
  · simpa only [a,after,succ] using replace i

/-- Closed slicing gives drawings for every coloring of the same two
geometric neighborhoods. In original coordinates, each old surgery chart
is carried to the new chart by the prescribed pointwise replacement. -/
theorem exists_drawings_with_framed_replacement (h : FennRourkeInsertion P Q)
    (slice : ∀ G : ColoredRibbonSurface C [] [], ∃ (H : ColoredRibbonSurface C [] [])
      (D : StandardProjection H) (d : D.SlicedProjection), d.realization = G.isotopyClass) :
    ∃ (A : P.FramedAnnuli) (B : Q.FramedAnnuli)
      (p : (c : Fin m → C) → ColoredSurgeryProjection P c)
      (q : (c : Fin (m+1) → C) → ColoredSurgeryProjection Q c),
      (B.annulus (h.components 0)).support ⊆ interior h.cylinder.window ∧
      (∀ i u, u ∈ unitSquare → h.cylinder.replaces ((A.annulus i).param u)
        ((B.annulus (h.components i.succ)).param u)) ∧
      (∀ c i u, u ∈ unitSquare → (p c).ambient.forward (1,(A.annulus i).param u) =
        ((p c).alignedAnnulus i).param u) ∧
      ∀ c i u, u ∈ unitSquare → (q c).ambient.forward (1,(B.annulus i).param u) =
        ((q c).alignedAnnulus i).param u := by
  obtain ⟨A,B,_,sub,geom⟩ := h.exists_framedAnnuli_replacing
  choose p _ active using fun c ↦ A.exists_projection_aligning (P.exists_coloredSurgeryProjection c slice).some
  choose q _ active' using fun c ↦ B.exists_projection_aligning (Q.exists_coloredSurgeryProjection c slice).some
  exact ⟨A,B,p,q,sub,fun i ↦ (geom i).2.1,active,active'⟩

end FennRourkeInsertion
end Turaev94.KirbyCalculus
