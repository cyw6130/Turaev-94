/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.Soundness.BraidCuts
public import Turaev94.RibbonGraphs.Soundness.ThroughStrip
public import Turaev94.RibbonGraphs.Completeness.TripleWords
import Turaev94.RibbonGraphs.Completeness.ColoredDeformation

/-!
# Rescaled strips of both resolutions of the triple point

The two regular cuts lie halfway between successive crossing heights. Their
orders record the transpositions encountered from bottom to top. One ambient
isotopy gives product collars at both cuts while fixing the three crossing
levels. Each of the three rescaled tangles carries the original band colors.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.TriplePoint

open CategoryTheory Set Filter
open scoped Topology

noncomputable section

/-- The heights separating the three events, including the original slab faces. -/
def faceHeight : Fin 4 → ℝ := ![0,15/32,17/32,1]

/-- The three closed strips, in increasing order. -/
def eventStrip (k : Fin 3) : HeightStrip where
  lower := faceHeight k.castSucc
  upper := faceHeight k.succ
  lower_nonneg := by fin_cases k <;> norm_num [faceHeight]
  lt := by fin_cases k <;> norm_num [faceHeight]
  upper_le_one := by fin_cases k <;> norm_num [faceHeight]

/-- The unique event in each displayed interval is the crossing missed by the
indicated band, counted in opposite orders in the two resolutions. -/
theorem cutHeight_mem_eventStrip (r : Bool) (j k : Fin 3) :
    cutHeight r j ∈ Ioo (eventStrip k).lower (eventStrip k).upper ↔
      j = (if r then k else k.rev) := by
  cases r <;> fin_cases j <;> fin_cases k <;>
    norm_num [eventStrip,faceHeight,cutHeight,level,bias,front,rear,Fin.rev]

/-- Slot occupied by each original band at a cut. -/
def faceSlot (r : Bool) : Fin 4 → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | 1 => if r then Equiv.swap 1 2 else Equiv.swap 0 1
  | 2 => if r then (Equiv.swap 1 2).trans (Equiv.swap 0 1)
         else (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | 3 => Fin.revPerm

private def windowLower : Bool → ℝ := fun j ↦ if j then 1/2 else 7/16
private def windowUpper : Bool → ℝ := fun j ↦ if j then 9/16 else 1/2
private def interiorFace : Bool → Fin 4 := fun j ↦ if j then 2 else 1

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Full-width collars at both regular cuts, with the two original boundary collars. -/
theorem exists_collared_resolution (r : Bool) (a b c : SignedColor C) :
    let G := (tangle (bias r) a b c).val
    ∃ (I : AmbientIsotopy) (hI : I.Collared),
      (∀ τ p, (I.forward (τ,p)).2.2 = p.2.2) ∧
      (∀ τ p k, p.2.2 = cutHeight r k → I.forward (τ,p) = p) ∧
      ∀ j, HeightStrip.HasBandCollar (I.mapColoredSurface G hI).surface
        (faceHeight j) (faceSlot r j) := by
  obtain ⟨I,hI,off,ht,prod⟩ := (strips (bias r)).exists_isotopy_vertical_at_cuts
    (Finset.univ : Finset Bool) windowLower (faceHeight ∘ interiorFace) windowUpper
    (faceSlot r ∘ interiorFace)
    (by intro j _; cases j <;> norm_num [windowLower,windowUpper,interiorFace,faceHeight])
    (by intro j _ k _ h; cases j <;> cases k <;> first | exact (h rfl).elim |
          apply disjoint_left.mpr; intro z h₁ h₂; norm_num [windowLower,windowUpper] at h₁ h₂; grind)
  refine ⟨I,hI,ht,?_,?_⟩
  · intro τ p k he
    apply off
    intro j _
    rw [he]
    cases r <;> cases j <;> fin_cases k <;>
      norm_num [cutHeight,level,bias,windowLower,windowUpper,front,rear]
  · intro j
    fin_cases j
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show faceHeight 0 < 1/4 by norm_num [faceHeight]))] with z hz
      intro i u _
      change I.forward (1,shiftedParam i (horizontal (bias r) i) (depth i) (u,z)) = _
      rw [shiftedParam_apply,off 1 _ (fun j _ h ↦ by
        have h' : windowLower j < z := h.1
        cases j <;> norm_num [windowLower] at h' <;> linarith),rectangleParam_apply]
      obtain ⟨hw,ha⟩ := bottom hz.le
      change Fin 3 at i
      change _ = ((i.val : ℝ) + 1 - 1/10 + u/5,0,z)
      fin_cases i <;> norm_num [horizontal,depth,hw,ha]
    · exact (prod false (Finset.mem_univ _)).filter_mono nhdsWithin_le_nhds
    · exact (prod true (Finset.mem_univ _)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds (show 3/4 < faceHeight 3 by norm_num [faceHeight]))] with z hz
      intro i u _
      change I.forward (1,shiftedParam i (horizontal (bias r) i) (depth i) (u,z)) = _
      rw [shiftedParam_apply,off 1 _ (fun j _ h ↦ by
        have h' : z < windowUpper j := h.2
        cases j <;> norm_num [windowUpper] at h' <;> linarith),rectangleParam_apply]
      obtain ⟨hw,ha⟩ := top hz.le
      change Fin 3 at i
      change _ = ((i.rev.val : ℝ) + 1 - 1/10 + u/5,0,z)
      fin_cases i <;> norm_num [horizontal,depth,hw,ha,Fin.rev] <;> ring

/-- Signed colors in slot order at each of the four faces. -/
def faceColors (r : Bool) (j : Fin 4) (a b c : SignedColor C) : List (SignedColor C) :=
  List.ofFn fun i ↦ ![a,b,c] ((faceSlot r j).symm i)

private def colorSlot (r : Bool) (j : Fin 4) (a b c : SignedColor C) :
    Fin 3 ≃ Fin (faceColors r j a b c).length :=
  (faceSlot r j).trans (finCongr (by simp [faceColors]))

/-- The three colored unit-height tangles are the normalized restrictions of the
same ambient representative of the resolved triple point, including their entire charts. -/
theorem exists_rescaled_strips (r : Bool) (a b c : SignedColor C) :
    let G := (tangle (bias r) a b c).val
    ∃ (I : AmbientIsotopy) (hI : I.Collared),
      AmbientIsotopic G (I.mapColoredSurface G hI) ∧
      ∀ k : Fin 3, ∃ H : ColoredRibbonTangle C (faceColors r k.castSucc a b c)
          (faceColors r k.succ a b c),
        ∃ bands : Fin 3 ≃ Fin H.val.surface.bands, ∀ i,
          H.val.bandColor (bands i) = G.bandColor i ∧
          ∀ p, (H.val.surface.band (bands i)).param p =
            (eventStrip k).normalize (I.endpoint ((G.surface.band i).param
              (p.1,(eventStrip k).height p.2))) := by
  let G := (tangle (bias r) a b c).val
  obtain ⟨I,hI,ht,_,collar⟩ := exists_collared_resolution r a b c
  let K := I.mapColoredSurface G hI
  refine ⟨I,hI,I.ambientIsotopic_mapColoredSurface G hI,?_⟩
  intro k
  let S := eventStrip k
  let j (e : Base) : Fin 4 := e.casesOn k.castSucc k.succ
  let perm (e : Base) : Fin K.surface.bands ≃
      Fin (e.casesOn (faceColors r k.castSucc a b c).length (faceColors r k.succ a b c).length) :=
    match e with | .bottom => colorSlot r k.castSucc a b c | .top => colorSlot r k.succ a b c
  have hz (i) (p : ℝ × ℝ) (_ : p ∈ unitSquare) : ((K.surface.band i).param p).2.2 = p.2 := by
    exact (ht 1 ((G.surface.band i).param p)).trans (by
      obtain ⟨u,z⟩ := p
      change (shiftedParam i _ _ (u,z)).2.2 = z
      rw [shiftedParam_apply])
  have hc (e : Base) : HeightStrip.HasBandCollar K.surface (S.height e.coordinate) (perm e) := by
    have he : S.height e.coordinate = faceHeight (j e) := by
      cases e <;> simp [S,eventStrip,HeightStrip.height,Base.coordinate,j]
    rw [he]
    cases e <;> exact collar _
  have color (f : Fin 4) (i : Fin 3) : HeightStrip.throughColor (K.surface.band i) (K.bandColor i) =
      (faceColors r f a b c).get (colorSlot r f a b c i) := by
    simp only [faceColors,List.get_ofFn,colorSlot]
    change HeightStrip.throughColor (K.surface.band i) (K.bandColor i) =
      ![a,b,c] ((faceSlot r f).symm (faceSlot r f i))
    rw [Equiv.symm_apply_apply]
    generalize h : (![a,b,c] i) = d
    change (if strandStart (![a,b,c] i) = .top then SignedColor.down (strandColor (![a,b,c] i))
      else SignedColor.up (strandColor (![a,b,c] i))) = d
    rw [h]
    cases d <;> rfl
  let H := S.coloredTangle K.surface hz K.bandColor perm hc (color k.castSucc) (color k.succ)
  exact ⟨H,Equiv.refl _,fun _ ↦ ⟨rfl,fun _ ↦ rfl⟩⟩

end

end Turaev94.RibbonGraphs.TriplePoint
