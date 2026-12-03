/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.SlicedHeightSlicing

/-!
# Serializing two projected diagrams

The right diagram admits a collared ambient motion that moves all of its events
above the left ones and preserves its literal read word. On the resulting lateral
placement the horizontal projection is generic.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs

open Set CategoryTheory StandardProjection HeightShift

noncomputable section

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {H : ColoredRibbonSurface C u v}
    {D : StandardProjection G} {E : StandardProjection H}

/-- A uniform positive distance from both boundary planes for all event intervals. -/
theorem StandardProjection.IsGeneric.exists_event_margin (hd : D.IsGeneric) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1/4 ∧ ∀ e : Event G, e.Occurs → m ≤ e.lower D ∧ e.upper D ≤ 1-m := by
  let f (e : Event G) := min (e.lower D) (1-e.upper D)
  obtain ⟨b,hb,h⟩ := (hd.finite.image f).isCompact.exists_forall_le' continuous_id.continuousOn
    (by rintro _ ⟨e,he,rfl⟩; obtain ⟨hl,hu⟩ := e.heights_interior D he; exact lt_min hl.1 (sub_pos.mpr hu.2))
  refine ⟨min b (1/4),lt_min hb (by norm_num),min_le_right ..,fun e he ↦ ?_⟩
  have le : min b (1/4) ≤ f e := (min_le_left ..).trans (h _ (mem_image_of_mem f he))
  exact ⟨le.trans (min_le_left ..),by linarith [le.trans (min_le_right (e.lower D) (1-e.upper D))]⟩

/-- Push all right events past the left ones. The interior height `start` can be
chosen within a bottom collar of the right surface, and `finish` within a top
collar of the left surface. The transport includes all coupon-center fibers. -/
theorem StandardProjection.SlicedProjection.exists_separating_deformation (d : SlicedProjection D) (e : SlicedProjection E)
    {start finish : ℝ} (hs : 0 < start) (hf : finish < 1) :
    ∃ (I : Deformation) (n : SlicedProjection (I.projection H E)), n.readWord = e.readWord ∧
      finish < I.heightMap start ∧
      (∀ a : Event G, a.Occurs → a.upper D < I.heightMap start) ∧
      ∀ b : Event (I.graph H), b.Occurs → finish < b.lower (I.projection H E) ∧
        ∀ a : Event G, a.Occurs → a.upper D < b.lower (I.projection H E) := by
  obtain ⟨l,hl,_,hL⟩ := d.generic.exists_event_margin
  obtain ⟨r,hr,hr',hR⟩ := e.generic.exists_event_margin
  let lo := min r start
  let target := max (1-l) finish
  have hlo : 0 < lo := lt_min hr hs
  have hhi : lo ≤ 1-r := (min_le_left ..).trans (by linarith)
  obtain ⟨J,ψ,k,b,coll,sm,speed,ep,fiber,hk,ht,ha⟩ := exists_affine_collar_isotopy hlo hhi
    (show 1-r < 1 by linarith) (max_lt (by linarith : 1-l < 1) hf)
  let I : Deformation := ⟨J,ψ,sm,speed,ep,coll,fiber⟩
  have bound : target < ψ lo := by rw [ha _ ⟨le_rfl,hhi⟩]; linarith [mul_pos hk hlo]
  have hb : target < I.heightMap start := bound.trans_le (I.strictMono.monotone (min_le_right ..))
  have hc : I.PreservesCouponCenters H E := by
    intro q
    obtain ⟨h₁,h₂⟩ := hR (.coupon q) trivial
    change r ≤ (E.frame q).bottom at h₁
    change (E.frame q).top ≤ 1-r at h₂
    have h₃ : lo ≤ (E.frame q).bottom := (min_le_left ..).trans h₁
    have h₄ := (E.frame q).height_pos.le
    change ψ _ = (ψ _ + ψ _) / 2
    rw [ha _ ⟨by linarith,by linarith⟩,ha _ ⟨h₃,h₄.trans h₂⟩,ha _ ⟨h₃.trans h₄,h₂⟩]
    ring
  obtain ⟨n,_,word⟩ := I.exists_slicing H E hc e
  refine ⟨I,n,word,(le_max_right ..).trans_lt hb,fun a ho ↦ ((hL a ho).2.trans (le_max_left ..)).trans_lt hb,?_⟩
  intro b ho
  obtain ⟨b,rfl⟩ := (I.events H).surjective b
  have le : lo ≤ b.lower E := (min_le_left ..).trans (hR b ((I.event_occurs H b).mp ho)).1
  rw [I.event_lower]
  have lt := bound.trans_le (I.strictMono.monotone le)
  exact ⟨(le_max_right ..).trans_lt lt,fun a h ↦ ((hL a h).2.trans (le_max_left ..)).trans_lt lt⟩

/-- A generic, laterally separated surface representing the juxtaposition of the
left graph with an isotopic copy of the right graph reading the identical word. -/
theorem StandardProjection.SlicedProjection.exists_generic_juxtaposition (d : SlicedProjection D) (e : SlicedProjection E) :
    ∃ (I : Deformation) (n : SlicedProjection (I.projection H E))
      (K : ColoredRibbonSurface C (s++u) (t++v)) (P : StandardProjection K),
      n.readWord = e.readWord ∧ AmbientIsotopic H (I.graph H) ∧ IsJuxtaposition G (I.graph H) K ∧ P.IsGeneric := by
  obtain ⟨I,n,word,_,_,sep⟩ := d.exists_separating_deformation e (start := 1/2) (finish := 1/2) (by norm_num) (by norm_num)
  obtain ⟨Q,L,R,hl,hr⟩ := exists_coupon_preserving_placement D (I.projection H E)
  exact ⟨I,n,Q.coloredSurface,Q.projection D (I.projection H E) L R hl hr,word,I.ambientIsotopic_mapColoredSurface H I.collared,
    ⟨Q.juxtaposition⟩,Q.generic_projection d.generic n.generic L R hl hr (fun a ha b hb ↦ (sep b hb).2 a ha)⟩

end

end Turaev94.RibbonGraphs
