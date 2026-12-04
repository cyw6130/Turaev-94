/-
Copyright (c) 2026 Yuwen Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuwen Chen
-/
module

public import Turaev94.RibbonGraphs.RealizationProofs.CurlFibers
public import Turaev94.RibbonGraphs.RealizationProofs.DrawnSurface

/-!
# A planar ambient motion drawing a snake on a vertical ribbon

Compress the two-extremum height profile to a small interval in the interior
of the slab. A pair of horizontal and vertical shears draws this profile on
the core. Their commutator fixes collars on both boundary planes, and the
opposite horizontal shears give the two placements of the ordinary branch.
-/

@[expose] public section

namespace Turaev94.RibbonGraphs.Snake

open Set CategoryTheory
open scoped ContDiff

noncomputable section

def handed : Base → ℝ
  | .top => 1
  | .bottom => -1

def mask (r : ℝ) := Real.smoothTransition ((4 - (32*r)^2)/3)

private theorem mask_one {r : ℝ} (hr : |r| ≤ 1/32) : mask r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  obtain ⟨a,b⟩ := abs_le.mp hr
  nlinarith [mul_nonneg (show 0 ≤ 1/32-r by linarith) (show 0 ≤ 1/32+r by linarith)]

private theorem mask_zero {r : ℝ} (hr : 1/16 ≤ |r|) : mask r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs r, mul_nonneg (sub_nonneg.mpr hr) (by positivity : 0 ≤ |r| + 1/16)]

def verticalShift (dir : Base) (x : ℝ) := handed dir * ((x-1)*mask (x-1))

theorem verticalShift_bound (dir : Base) (x : ℝ) : |verticalShift dir x| ≤ 1/16 := by
  by_cases h : 1/16 ≤ |x-1|
  · simp [verticalShift, mask_zero h]
  have hm : |mask (x-1)| ≤ 1 := abs_le.mpr
    ⟨by unfold mask; linarith [Real.smoothTransition.nonneg ((4-(32*(x-1))^2)/3)],
      Real.smoothTransition.le_one _⟩
  have le := mul_le_mul_of_nonneg_left hm (abs_nonneg (x-1))
  cases dir <;> simpa [verticalShift, handed, abs_mul] using (le.trans (by simpa using (le_of_not_ge h)))

private theorem verticalShift_linear (dir : Base) {x : ℝ} (hx : |x-1| ≤ 1/32) :
    verticalShift dir x = handed dir * (x-1) := by simp [verticalShift,mask_one hx]

def localTime (z : ℝ) := 32*(z-1/2)
def embedTime (t : ℝ) := 1/2+t/32

def displacement (R z : ℝ) := (Curl.coreZ R (localTime z) - localTime z)/32

theorem coreZ_outside (R t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) : Curl.coreZ R t = t := by
  have hc : t ≤ 1/4 ∨ 3/4 ≤ t := ht.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  simp [Curl.coreZ, (Twist.boundary_angle 1 hc).2, HeightShift.height, HeightShift.scale,
    HeightShift.positivePart, Real.smoothTransition.one_of_one_le]

private theorem displacement_zero (R : ℝ) {z : ℝ} (hz : z ≤ 3/8 ∨ 5/8 ≤ z) :
    displacement R z = 0 := by
  have h : localTime z ≤ 0 ∨ 1 ≤ localTime z := by
    unfold localTime
    rcases hz with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  simp [displacement,coreZ_outside R _ h]

theorem abs_displacement_le (R z : ℝ) : |displacement R z| ≤ 1/32 := by
  by_cases h : localTime z ∈ Icc (0:ℝ) 1
  · have hz := HeightShift.height_mem (R*Twist.sine 1 (localTime z)) h
    change Curl.coreZ R (localTime z) ∈ Icc 0 1 at hz
    apply abs_le.mpr
    constructor <;> unfold displacement <;> linarith [h.1,h.2,hz.1,hz.2]
  · have ho : localTime z ≤ 0 ∨ 1 ≤ localTime z := by
      contrapose! h
      exact ⟨h.1.le,h.2.le⟩
    simp [displacement, coreZ_outside R _ ho]

def horizontalShift (R : ℝ) (dir : Base) (z : ℝ) := handed dir * displacement R z

def across (h : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  (p.1 + t*h p.2.2, p.2)

def lift (v : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  (p.1, p.2.1, p.2.2 + t*v p.1)

def forward (h v : ℝ → ℝ) (t : ℝ) (p : Space) :=
  across h (-1) (lift v t (across h 1 (lift v (-t) p)))

def backward (h v : ℝ → ℝ) (t : ℝ) (p : Space) :=
  lift v t (across h (-1) (lift v (-t) (across h 1 p)))

private theorem shifted_collar {v : ℝ → ℝ} (hv : ∀ x, |v x| ≤ 1/16)
    {t z : ℝ} (ht : t ∈ Icc 0 1) (hz : z ≤ 1/4 ∨ 3/4 ≤ z) (x : ℝ) :
    z + -t*v x ≤ 3/8 ∨ 5/8 ≤ z + -t*v x := by
  have m : |t * v x| ≤ 1/16 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by simpa using hv x)
  rcases abs_le.mp m with ⟨a,b⟩
  exact hz.imp (fun h ↦ by linarith) (fun h ↦ by linarith)

theorem stationary {h v : ℝ → ℝ} (hh : ∀ z, z ≤ 3/8 ∨ 5/8 ≤ z → h z = 0)
    (hv : ∀ x, |v x| ≤ 1/16) {t : ℝ} (ht : t ∈ Icc 0 1) (p : Space)
    (hp : p.2.2 ≤ 1/4 ∨ 3/4 ≤ p.2.2) :
    forward h v t p = p ∧ backward h v t p = p := by
  obtain ⟨x,y,z⟩ := p
  change z ≤ 1/4 ∨ 3/4 ≤ z at hp
  have hz : h z = 0 := hh z (hp.imp (fun g ↦ by linarith) (fun g ↦ by linarith))
  have hz' := hh _ (shifted_collar hv ht hp x)
  have add : z + -t*v x + t*v x = z := by ring
  simp [forward,backward,across,lift,hz,hz',add,-neg_mul]

theorem maps {h v : ℝ → ℝ} (hh : ∀ z, z ≤ 3/8 ∨ 5/8 ≤ z → h z = 0)
    (hv : ∀ x, |v x| ≤ 1/16) {t : ℝ} (ht : t ∈ Icc 0 1) {p : Space} (hp : p ∈ slab) :
    forward h v t p ∈ slab ∧ backward h v t p ∈ slab := by
  by_cases near : p.2.2 ≤ 1/4 ∨ 3/4 ≤ p.2.2
  · rcases stationary hh hv ht p near with ⟨a,b⟩
    exact ⟨a.symm ▸ hp,b.symm ▸ hp⟩
  push Not at near
  have bound (x) : -(1/16) ≤ t*v x ∧ t*v x ≤ 1/16 := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by simpa using hv x)
  constructor <;> change _ ∈ Icc (0:ℝ) 1 <;> dsimp only [forward,backward,lift,across]
  all_goals constructor <;> first
    | linarith only [near.1,near.2,(bound p.1).1,(bound p.1).2,
        (bound (p.1 + 1*h (p.2.2 + -t*v p.1))).1,(bound (p.1 + 1*h (p.2.2 + -t*v p.1))).2]
    | linarith only [near.1,near.2,(bound (p.1+1*h p.2.2)).1,(bound (p.1+1*h p.2.2)).2,
        (bound (p.1+1*h p.2.2 + -1*h (p.2.2 + -t*v (p.1+1*h p.2.2)))).1,
        (bound (p.1+1*h p.2.2 + -1*h (p.2.2 + -t*v (p.1+1*h p.2.2)))).2]

theorem smooth_forward {h v : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ forward h v p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × Space ↦ backward h v p.1 p.2) := by
  unfold forward backward across lift
  constructor <;> fun_prop

theorem horizontalShift_zero R dir (z : ℝ) (hz : z ≤ 3/8 ∨ 5/8 ≤ z) :
    horizontalShift R dir z = 0 := by simp [horizontalShift,displacement_zero R hz]

/-- Reflection of the horizontal shears exchanges the two snake placements. -/
def isotopy (R : ℝ) (dir : Base) : AmbientIsotopy where
  forward p := forward (horizontalShift R dir) (verticalShift dir) p.1 p.2
  backward p := backward (horizontalShift R dir) (verticalShift dir) p.1 p.2
  smooth := by
    apply (smooth_forward ?_ ?_).1
    · unfold horizontalShift displacement localTime
      have := Curl.smooth_coreZ R
      fun_prop
    · unfold verticalShift mask
      fun_prop
  smooth_inv := by
    apply (smooth_forward ?_ ?_).2
    · unfold horizontalShift displacement localTime
      have := Curl.smooth_coreZ R
      fun_prop
    · unfold verticalShift mask
      fun_prop
  left_inv t _ p _ := by
    obtain ⟨x,y,z⟩ := p
    simp [forward,backward,across,lift]
  right_inv t _ p _ := by
    obtain ⟨x,y,z⟩ := p
    simp [forward,backward,across,lift]
  maps_slab _ ht _ hp := (maps (horizontalShift_zero R dir) (verticalShift_bound dir) ht hp).1
  inv_maps_slab _ ht _ hp := (maps (horizontalShift_zero R dir) (verticalShift_bound dir) ht hp).2
  start p _ := by simp [forward,across,lift]
  fixed _ ht p hp := (stationary (horizontalShift_zero R dir) (verticalShift_bound dir) ht p
    (hp.imp (fun h ↦ by linarith) (fun h ↦ by linarith))).1

theorem collared (R : ℝ) (dir : Base) : (isotopy R dir).Collared :=
  ⟨1/4,by norm_num,fun p hp ↦ (stationary (horizontalShift_zero R dir)
    (verticalShift_bound dir) (t := 1) ⟨zero_le_one,le_rfl⟩ p
    (hp.imp LT.lt.le (fun h ↦ by linarith))).1⟩

/-- Height and horizontal coordinate of the deformed vertical core. -/
def coreHeight (R z : ℝ) := z + displacement R z

def coreAbscissa (R : ℝ) (dir : Base) (z : ℝ) :=
  1 + handed dir * displacement R z - handed dir * displacement R (coreHeight R z)

theorem coreHeight_eq (R z : ℝ) : coreHeight R z = embedTime (Curl.coreZ R (localTime z)) := by
  unfold coreHeight displacement embedTime localTime
  ring

theorem endpoint_core (R : ℝ) (dir : Base) (z : ℝ) :
    (isotopy R dir).endpoint (1,0,z) = (coreAbscissa R dir z,0,coreHeight R z) := by
  have h := abs_displacement_le R z
  have hv : verticalShift dir 1 = 0 := by simp [verticalShift]
  have hv' : verticalShift dir (1+horizontalShift R dir z) = displacement R z := by
    rw [verticalShift_linear]
    · cases dir <;> simp [horizontalShift,handed]
    · cases dir <;> simpa [horizontalShift,handed] using h
  dsimp only [AmbientIsotopy.endpoint,isotopy,forward,across,lift]
  simp only [hv,hv',mul_zero,add_zero,one_mul,neg_one_mul]
  rfl

/-- On a fixed height fiber the abscissa orders the branches strictly by the
original height, in opposite orders for the two placements. -/
theorem coreAbscissa_sub_of_height_eq (R : ℝ) (dir : Base) {x z : ℝ}
    (h : coreHeight R x = coreHeight R z) :
    coreAbscissa R dir x - coreAbscissa R dir z = handed dir * (z-x) := by
  unfold coreAbscissa
  rw [h]
  change x + displacement R x = z + displacement R z at h
  linear_combination handed dir * h

/-- The deformed single band is a model of the identity on its directed color. -/
theorem ambientIsotopic_vertical {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] (R : ℝ) (a : SignedColor C) :
    AmbientIsotopic ((isotopy R (strandStart a)).drawnTangle (collared R _) [a]).val
      (verticalTangle [a]).val :=
  ambientIsotopic_equivalence.symm ((isotopy R _).ambientIsotopic_drawnTangle (collared R _) [a])

end

end Turaev94.RibbonGraphs.Snake
