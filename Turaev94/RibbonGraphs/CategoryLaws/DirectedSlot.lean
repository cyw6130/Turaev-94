/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.CategoryLaws.BaseOrientation
public import Turaev94.RibbonGraphs.CategoryLaws.BandEdgeTransport
import Turaev94.RibbonGraphs.JuxtaposedPieces
import Turaev94.RibbonGraphs.CategoryLaws.SeamTransport

/-!
# The distinguished corner at a starting free port

At a bottom starting port the directed side meets the right end of the
physical interval. At a top starting port it meets the left end. A motion
fixing the boundary therefore carries the entire designated side to its
partner whenever the starting port is free.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory MonoidalCategory

/-- Endpoint of the physical slot selected by the directed side at a starting port. -/
noncomputable def Base.startCorner (e : Base) {n : ℕ} (i : Fin n) : Space :=
  (if e = .bottom then (i.val:ℝ)+1+1/10 else (i.val:ℝ)+1-1/10,0,e.coordinate)

theorem RibbonSurface.startCorner_mem_directedSide (G : RibbonSurface k l) (e : Base)
    (i : Fin (e.slots k l)) (b : Fin G.bands) (start : G.freeEnd e i = (b,(G.band b).start)) :
    e.startCorner i ∈ (G.band b).directedSide := by
  let B := G.band b
  let d := B.start
  let f (x : ℝ) := (B.param (x,d.coordinate)).1
  let lo : ℝ := (i.val:ℝ)+1-1/10
  let hi : ℝ := (i.val:ℝ)+1+1/10
  have base : B.base d = standardInterval i e.coordinate := by simpa only [start] using G.base_freeEnd e i
  have width (x : ℝ) (hx : x ∈ Icc 0 1) : B.param (x,d.coordinate) ∈ standardInterval i e.coordinate :=
    base ▸ (show B.param (x,d.coordinate) ∈ B.base d from ⟨x,hx,rfl⟩)
  have att (v : ℝ) (hv : v ∈ Icc lo hi) : ∃ x ∈ Icc 0 1, f x = v := by
    have h : (v,0,e.coordinate) ∈ B.base d := base.symm ▸ (show (v,0,e.coordinate) ∈ standardInterval i e.coordinate from ⟨hv,rfl,rfl⟩)
    obtain ⟨x,hx,he⟩ := h
    exact ⟨x,hx,congrArg Prod.fst he⟩
  have bounds : lo ≤ hi := by dsimp [lo,hi]; linarith
  obtain ⟨x,hx,hx'⟩ := att lo ⟨le_rfl,bounds⟩
  obtain ⟨y,hy,hy'⟩ := att hi ⟨bounds,le_rfl⟩
  have z0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have orders : (d=e → StrictMonoOn f (Icc 0 1)) ∧ (d≠e → StrictAntiOn f (Icc 0 1)) := by
    simpa only [start] using G.freeBase_width_order e i
  have inc (eq : d=e) : f 0 = lo ∧ f 1 = hi := by
    have m := (orders.1 eq).monotoneOn
    exact ⟨le_antisymm ((m z0 hx hx.1).trans_eq hx') (width _ z0).1.1,
      le_antisymm (width _ z1).1.2 (hy' ▸ m hy z1 hy.2)⟩
  have dec (ne : d≠e) : f 0 = hi ∧ f 1 = lo := by
    have m := (orders.2 ne).antitoneOn
    exact ⟨le_antisymm (width _ z0).1.2 (hy' ▸ m z0 hy hy.1),
      le_antisymm ((m hx z1 hx.2).trans_eq hx') (width _ z1).1.1⟩
  let c : ℝ := if d = .bottom then 1 else 0
  have cw : c ∈ Icc 0 1 := by dsimp [c]; split_ifs <;> norm_num
  have xc : f c = if e = .bottom then hi else lo := by
    by_cases ed : d = e
    · obtain eb|et : e = .bottom ∨ e = .top := by cases e <;> simp
      · simpa [c,ed,eb] using (inc ed).2
      · simpa [c,ed,et] using (inc ed).1
    · obtain eb|et : e = .bottom ∨ e = .top := by cases e <;> simp
      · have dt : d = .top := by cases h : d <;> simp_all
        simpa [c,dt,eb] using (dec ed).1
      · have db : d = .bottom := by cases h : d <;> simp_all
        simpa [c,db,et] using (dec ed).2
  have dz : d.coordinate ∈ Icc 0 1 := by cases d <;> norm_num [Base.coordinate]
  exact ⟨d.coordinate,dz,Prod.ext xc (Prod.ext (width c cw).2.1 (width c cw).2.2)⟩

theorem Band.directedSide_subset_support (B : Band) : B.directedSide ⊆ B.support := by
  rintro _ ⟨z,hz,rfl⟩
  exact mem_image_of_mem B.param (show (_,z) ∈ unitSquare from ⟨by split_ifs <;> norm_num,hz⟩)

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {r s : List (SignedColor C)} {G H : ColoredRibbonSurface C r s} {I : AmbientIsotopy}

/-- If the starting base lies on a boundary plane, a colored matching transports the marked side. -/
theorem ColoredMatching.image_directedSide_of_free_start (m : ColoredMatching I G H) (e : Base)
    (i : Fin (e.slots r.length s.length)) (b : Fin G.surface.bands) (hs : G.surface.freeEnd e i = (b,(G.surface.band b).start)) :
    I.endpoint '' (G.surface.band b).directedSide = (H.surface.band (m.bands b)).directedSide := by
  have same (b' : Fin H.surface.bands) : b' = m.bands b → H.surface.freeEnd e i = (b',(H.surface.band b').start) := by
    rintro rfl
    have hh := m.freeEnd_eq e i
    rw [hs] at hh
    exact hh.symm.trans (Prod.ext rfl (m.band_bases b).choose_spec.1)
  have hs' := same _ rfl
  have moves {J : AmbientIsotopy} {A B : ColoredRibbonSurface C r s} (m' : ColoredMatching J A B)
      (j : Fin A.surface.bands) (x : A.surface.freeEnd e i = (j,(A.surface.band j).start))
      (y : B.surface.freeEnd e i = (m'.bands j,(B.surface.band (m'.bands j)).start)) :
      MapsTo J.endpoint (A.surface.band j).directedSide (B.surface.band (m'.bands j)).directedSide := by
    apply m'.mapsTo_directedSide_of_contact j
    have fixed : J.endpoint (e.startCorner i) = e.startCorner i := J.fixed 1 ⟨zero_le_one,le_rfl⟩ _
      (by cases e <;> simp [Base.startCorner,Base.coordinate])
    exact ⟨_,⟨_,A.surface.startCorner_mem_directedSide e i j x,fixed⟩,B.surface.startCorner_mem_directedSide e i _ y⟩
  apply (moves m b hs hs').image_subset.antisymm
  intro p hp
  have hs'' : G.surface.freeEnd e i = (m.symm.bands (m.bands b),(G.surface.band (m.symm.bands (m.bands b))).start) := by
    simpa only [ColoredMatching.symm,Equiv.symm_apply_apply] using hs
  have reverse := moves m.symm (m.bands b) hs' hs'' hp
  simp only [ColoredMatching.symm,Equiv.symm_apply_apply] at reverse
  have ps := H.surface.in_slab p (H.surface.band_subset _ ((H.surface.band _).directedSide_subset_support hp))
  exact ⟨_,reverse,I.symm.leftInvOn_endpoint ps⟩

end Turaev94.RibbonGraphs

