import GMP.Near.Micro.Bits

/-!
# Sibling intervals for strict comparisons

Use an odd integer for the position of a stored row and an even
integer for a cut. Their highest differing bit always exists.
At that level the sibling interval gives a constant comparison
result for every entry of the interval.
-/

namespace GMP.Near.Geo

open GMP.Near.Micro

def flip (x : ℕ) := if x%2 = 0 then x+1 else x-1

def point (u i : ℕ) := high (2*u+1) i
def sibling (v i : ℕ) := flip (high (2*v) i)

variable {u v h i : ℕ}

theorem flip_eq {x y : ℕ} : x = flip y ↔ x/2 = y/2 ∧ x ≠ y := by
  unfold flip
  split <;> omega

theorem meet : point u i = sibling v i ↔ Split (2*u+1) (2*v) i := by
  rw [point,sibling,flip_eq,Split,next_high,next_high]

theorem cross (hu : u < 2^h) (hv : v ≤ 2^h) :
    ∃ i < h+2, point u i = sibling v i := by
  have size : 2^(h+2) = 2^h*4 := Nat.pow_add 2 h 2
  obtain ⟨j,hj,ok⟩ := Split.exists (n := h+2) (x := 2*u+1) (y := 2*v)
    (by omega) (by omega) (by omega)
  exact ⟨j,hj,meet.mpr ok⟩

theorem side (a : point u i = sibling v i) : u < v ↔ digit (2*v) i = 1 := by
  have split := meet.mp a
  constructor
  · intro lt
    exact (split.order (by omega)).2
  intro eq
  by_contra! ge
  have := (split.symm.order (by omega)).1
  omega

theorem point_lt (hu : u < 2^h) (i : ℕ) : point u i < 2*2^h+2 :=
  (Nat.div_le_self _ _).trans_lt (by omega)

theorem sibling_lt (hv : v ≤ 2^h) (i : ℕ) : sibling v i < 2*2^h+2 := by
  have le : high (2*v) i ≤ 2*v := Nat.div_le_self _ _
  unfold sibling flip
  split <;> omega

end GMP.Near.Geo
