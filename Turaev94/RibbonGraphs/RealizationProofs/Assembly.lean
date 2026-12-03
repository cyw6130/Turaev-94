/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Tangle
public import Turaev94.RibbonGraphs.RealizationProofs.Stacking
public import Turaev94.RibbonGraphs.RealizationProofs.Juxtaposition

/-!
# Assembling geometric representatives into the presentation clauses

A single sliced geometric stack or juxtaposition gives realization for every representative
of the same geometric operation. Uniqueness of its realized class follows from soundness on
sliced projections. All of these graph conclusions restrict to the tangle quotient.
-/

@[expose] public section

namespace Turaev94

open CategoryTheory RibbonGraphs StandardProjection

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {s t u v : List (SignedColor C)}

theorem WordEquiv.realizes_iff {mode : Bool} {w w' : RibbonWord s t} (h : WordEquiv mode w w')
    (g : RibbonGraphHom C s t) : w.Realizes g ↔ w'.Realizes g := by
  constructor
  · rintro ⟨K,D,d,hg,he⟩
    exact ⟨K,D,d,hg,he.trans h.allow_coupons⟩
  · rintro ⟨K,D,d,hg,he⟩
    exact ⟨K,D,d,hg,he.trans h.allow_coupons.symm⟩

/-- Uniqueness for a realized word needs only the implication from word equivalence to
equality in the geometric quotient. -/
theorem RibbonWord.Realizes.unique_of_sound {w : RibbonWord s t} {g k : RibbonGraphHom C s t}
    (hg : w.Realizes g) (hk : w.Realizes k)
    (sound : ∀ {A B : ColoredRibbonSurface C s t} {D : StandardProjection A} {E : StandardProjection B}
      (d : SlicedProjection D) (e : SlicedProjection E),
      WordEquiv true d.readWord e.readWord → d.realization = e.realization) : g = k := by
  obtain ⟨A,D,d,rfl,hd⟩ := hg
  obtain ⟨B,E,e,rfl,he⟩ := hk
  exact sound d e (hd.trans he.symm)

namespace RibbonGraphs

/-- Once a sliced stack has been constructed, every geometric stack realizes the same
composite word. -/
theorem StackedRepresentative.realizes_comp {G : ColoredRibbonSurface C s t}
    {H : ColoredRibbonSurface C t u} {J : ColoredRibbonSurface C s u}
    (S : StackedRepresentative G H J) {f : RibbonWord s t} {h : RibbonWord t u}
    (hj : (f.comp h).Realizes J.isotopyClass) {g : RibbonGraphHom C s u}
    (hg : ∃ K, Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g) : (f.comp h).Realizes g :=
  (S.exists_iff g).mp hg ▸ hj

/-- The full composition characterization from a sliced stack and geometric soundness. -/
theorem StackedRepresentative.realizes_comp_iff {G : ColoredRibbonSurface C s t}
    {H : ColoredRibbonSurface C t u} {J : ColoredRibbonSurface C s u}
    (S : StackedRepresentative G H J) {f : RibbonWord s t} {h : RibbonWord t u}
    (hj : (f.comp h).Realizes J.isotopyClass) (g : RibbonGraphHom C s u)
    (sound : ∀ {A B : ColoredRibbonSurface C s u} {D : StandardProjection A} {E : StandardProjection B}
      (d : SlicedProjection D) (e : SlicedProjection E),
      WordEquiv true d.readWord e.readWord → d.realization = e.realization) :
    (f.comp h).Realizes g ↔ ∃ K, Nonempty (StackedRepresentative G H K) ∧ K.isotopyClass = g :=
  ⟨fun hg ↦ (S.exists_iff g).mpr (hj.unique_of_sound hg sound),S.realizes_comp hj⟩

/-- Once any juxtaposition has been sliced, its class gives the realization for every
choice of geometric placement. -/
theorem IsJuxtaposition.realizes_tensor {G : ColoredRibbonSurface C s t}
    {H : ColoredRibbonSurface C u v} {J : ColoredRibbonSurface C (s ++ u) (t ++ v)}
    (S : IsJuxtaposition G H J) {f : RibbonWord s t} {h : RibbonWord u v}
    (hj : (f.tensor h).Realizes J.isotopyClass) {g : RibbonGraphHom C (s ++ u) (t ++ v)}
    (hg : ∃ K, IsJuxtaposition G H K ∧ K.isotopyClass = g) : (f.tensor h).Realizes g := by
  obtain ⟨K,hK,rfl⟩ := hg
  exact S.isotopyClass_eq hK ▸ hj

/-- The full tensor characterization from a sliced juxtaposition and geometric soundness. -/
theorem IsJuxtaposition.realizes_tensor_iff {G : ColoredRibbonSurface C s t}
    {H : ColoredRibbonSurface C u v} {J : ColoredRibbonSurface C (s ++ u) (t ++ v)}
    (S : IsJuxtaposition G H J) {f : RibbonWord s t} {h : RibbonWord u v}
    (hj : (f.tensor h).Realizes J.isotopyClass) (g : RibbonGraphHom C (s ++ u) (t ++ v))
    (sound : ∀ {A B : ColoredRibbonSurface C (s ++ u) (t ++ v)}
      {D : StandardProjection A} {E : StandardProjection B} (d : SlicedProjection D) (e : SlicedProjection E),
      WordEquiv true d.readWord e.readWord → d.realization = e.realization) :
    (f.tensor h).Realizes g ↔ ∃ K, IsJuxtaposition G H K ∧ K.isotopyClass = g :=
  ⟨fun hg ↦ ⟨J,S,hj.unique_of_sound hg sound⟩,S.realizes_tensor hj⟩

/-- Transfer the graph composition characterization at the forgotten tangle class. -/
theorem realizesTangle_comp_iff_of_graph {G : ColoredRibbonTangle C s t} {H : ColoredRibbonTangle C t u}
    {f : RibbonWord s t} {h : RibbonWord t u} {g : RibbonTangleHom C s u}
    (hgraph : (f.comp h).Realizes g.toRibbonGraphHom ↔
      ∃ K, Nonempty (StackedRepresentative G.val H.val K) ∧ K.isotopyClass = g.toRibbonGraphHom) :
    (f.comp h).RealizesTangle g ↔
      ∃ K : ColoredRibbonTangle C s u, Nonempty (StackedRepresentative G.val H.val K.val) ∧
        Quotient.mk _ K = g :=
  ((f.comp h).realizesTangle_iff g).trans (hgraph.trans (exists_stacked_tangle_iff G H g).symm)

/-- Transfer the graph tensor characterization at the forgotten tangle class. -/
theorem realizesTangle_tensor_iff_of_graph {G : ColoredRibbonTangle C s t} {H : ColoredRibbonTangle C u v}
    {f : RibbonWord s t} {h : RibbonWord u v} {g : RibbonTangleHom C (s ++ u) (t ++ v)}
    (hgraph : (f.tensor h).Realizes g.toRibbonGraphHom ↔
      ∃ K, IsJuxtaposition G.val H.val K ∧ K.isotopyClass = g.toRibbonGraphHom) :
    (f.tensor h).RealizesTangle g ↔
      ∃ K : ColoredRibbonTangle C (s ++ u) (t ++ v), IsJuxtaposition G.val H.val K.val ∧
        Quotient.mk _ K = g :=
  ((f.tensor h).realizesTangle_iff g).trans (hgraph.trans (exists_juxtaposed_tangle_iff G H g).symm)

end RibbonGraphs

end Turaev94
