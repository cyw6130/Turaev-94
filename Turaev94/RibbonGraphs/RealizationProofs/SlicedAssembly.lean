/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.Assembly
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedStacking
public import Turaev94.RibbonGraphs.RealizationProofs.SlicedGeneric

/-!
# Reading two consecutive blocks on a geometric representative

A partition into two geometrically complete and separated event blocks gives
a complete slicing. The left and right blocks of a serialized juxtaposition
read a tensor by interchange, with the ordinary outer strands read as identities.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.StandardProjection

open CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {s t u v b : List (SignedColor C)} {G : ColoredRibbonSurface C s t} {D : StandardProjection G}

/-- Two consecutive blocks cover every singular level, in increasing order. -/
structure Consecutive (lo : Slices D s b) (hi : Slices D b t) : Prop where
  cover : ∀ e : Event G, e.Occurs → e ∈ lo.events ∨ e ∈ hi.events
  lower_order : lo.events.Pairwise fun e f ↦ e.upper D < f.lower D
  upper_order : hi.events.Pairwise fun e f ↦ e.upper D < f.lower D
  separated : ∀ e ∈ lo.events, ∀ f ∈ hi.events, e.upper D < f.lower D

theorem Slices.occurs_of_mem {a b : List (SignedColor C)} (p : Slices D a b)
    {e : Event G} (h : e ∈ p.events) : e.Occurs := by
  induction p with
  | vertical => exact (List.not_mem_nil h).elim
  | step S _ ih =>
    rcases List.mem_cons.mp h with rfl|h'
    · exact S.feature.occurs
    · exact ih h'

variable {lo : Slices D s b} {hi : Slices D b t}

/-- Complete slicing of the actual projection from its two consecutive blocks. -/
noncomputable def Consecutive.slicing (h : Consecutive lo hi) (hg : D.IsGeneric) : SlicedProjection D where
  generic := hg
  slices := lo.append hi
  complete e := ⟨fun he ↦ (lo.append hi).occurs_of_mem he,fun he ↦ by simpa using h.cover e he⟩
  ordered := by
    rw [Slices.events_append,List.pairwise_append]
    exact ⟨h.lower_order,h.upper_order,h.separated⟩

theorem Consecutive.realizes_comp (h : Consecutive lo hi) (hg : D.IsGeneric)
    {f : RibbonWord s b} {g : RibbonWord b t} (hf : WordEquiv false lo.readWord f)
    (hh : WordEquiv false hi.readWord g) : (f.comp g).Realizes G.isotopyClass :=
  ⟨G,D,h.slicing hg,rfl,((lo.append_readWord hi).trans (.comp hf hh)).allow_coupons⟩

/-- Given the lower and upper blocks of a geometric stack, the stack supplies the
realization hypothesis of the composition characterization. -/
theorem _root_.Turaev94.RibbonGraphs.StackedRepresentative.realizes_comp_iff_of_slices
    {A : ColoredRibbonSurface C s b} {B : ColoredRibbonSurface C b t} (S : StackedRepresentative A B G)
    (h : Consecutive lo hi) (hg : D.IsGeneric) {f : RibbonWord s b} {g : RibbonWord b t}
    (hf : WordEquiv false lo.readWord f) (hh : WordEquiv false hi.readWord g) (k : RibbonGraphHom C s t)
    (sound : ∀ {M N : ColoredRibbonSurface C s t} {P : StandardProjection M} {Q : StandardProjection N}
      (p : SlicedProjection P) (q : SlicedProjection Q), WordEquiv true p.readWord q.readWord → p.realization = q.realization) :
    (f.comp g).Realizes k ↔ ∃ K, Nonempty (StackedRepresentative A B K) ∧ K.isotopyClass = k :=
  S.realizes_comp_iff (h.realizes_comp hg hf hh) k sound

variable {A : ColoredRibbonSurface C s t} {B : ColoredRibbonSurface C u v}
    {K : ColoredRibbonSurface C (s++u) (t++v)} {P : StandardProjection K}
    {left : Slices P (s++u) (t++u)} {right : Slices P (t++u) (t++v)}

/-- Reading the two padded geometric blocks in increasing height gives their tensor. -/
theorem Consecutive.realizes_tensor (h : Consecutive left right) (hg : P.IsGeneric)
    {f : RibbonWord s t} {g : RibbonWord u v}
    (hf : WordEquiv false left.readWord (f.tensor (.id u)))
    (hh : WordEquiv false right.readWord ((RibbonWord.id t).tensor g)) : (f.tensor g).Realizes K.isotopyClass := by
  have he := (WordEquiv.interchange (coupons := false) f (.id t) (.id u) g).symm.trans
    (.tensor (.compId _) (.idComp _))
  exact (he.realizes_iff _).mp (h.realizes_comp hg hf hh)

/-- The sliced tensor witness on a placement gives the tensor characterization at
every geometric representative of that placement. -/
theorem _root_.Turaev94.RibbonGraphs.IsJuxtaposition.realizes_tensor_iff_of_slices
    (S : IsJuxtaposition A B K) (h : Consecutive left right) (hg : P.IsGeneric)
    {f : RibbonWord s t} {g : RibbonWord u v}
    (hf : WordEquiv false left.readWord (f.tensor (.id u)))
    (hh : WordEquiv false right.readWord ((RibbonWord.id t).tensor g)) (k : RibbonGraphHom C (s++u) (t++v))
    (sound : ∀ {M N : ColoredRibbonSurface C (s++u) (t++v)} {L : StandardProjection M} {Q : StandardProjection N}
      (p : SlicedProjection L) (q : SlicedProjection Q), WordEquiv true p.readWord q.readWord → p.realization = q.realization) :
    (f.tensor g).Realizes k ↔ ∃ J, IsJuxtaposition A B J ∧ J.isotopyClass = k :=
  S.realizes_tensor_iff (h.realizes_tensor hg hf hh) k sound

end Turaev94.RibbonGraphs.StandardProjection
