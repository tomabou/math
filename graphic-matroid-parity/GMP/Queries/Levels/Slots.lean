import GMP.Queries.Levels.Fixed

/-!
# Maximum numbers of distinct row addresses

A graph and a bypass use disjoint addresses, including when
a physical row acquires several marked occurrences. The same
space is used at successive dates.
-/

namespace GMP.Queries.Levels

def factor (a : ℕ) := 2*Marks.capacity 1 a+2

theorem factor_pos (a : ℕ) : 0 < factor a := by unfold factor; omega

theorem marks_scale (a m : ℕ) : Marks.capacity m a = m*Marks.capacity 1 a := by
  induction a with
  | zero => simp [Marks.capacity]
  | succ a ih =>
    rw [Marks.capacity,Marks.capacity,ih]
    ring

theorem space (E : Bridge.Config) (a : ℕ) : E.capacity a = E.M*factor a := by
  rw [Bridge.Config.capacity,marks_scale,factor]
  ring

def slots (a m j : ℕ) := m*factor a^j

theorem slots_zero (a m : ℕ) : slots a m 0 = m := by simp [slots]

theorem slots_ge (a m j : ℕ) : m ≤ slots a m j :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (factor_pos a))

theorem slots_add (a m i j : ℕ) :
    slots a m (i+j) = slots a (slots a m i) j := by
  rw [slots,slots,slots,pow_add,Nat.mul_assoc]

theorem slots_one (a : ℕ) (E : Bridge.Config) : slots a E.M 1 = E.capacity a := by
  rw [space,slots,pow_one]

theorem down (a j : ℕ) (E : Bridge.Config) :
    slots a E.M (j+1) = slots a (E.capacity a) j := by
  rw [Nat.add_comm j 1,slots_add,slots_one]

end GMP.Queries.Levels
