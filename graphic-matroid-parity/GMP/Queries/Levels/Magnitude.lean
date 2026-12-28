import GMP.Queries.Levels.Frame

/-!
# Simultaneous bounds on name and threshold addresses

The estimates here concern the uncompressed scalar keys as well
as the actual vertex names.
-/

namespace GMP.Queries.Levels

structure Major (s : Frame) (X : ℕ) : Prop where
  base : 2 ≤ X
  channels : s.C ≤ X
  arity : s.k ≤ X
  horizon : s.T ≤ X
  ratio : s.A ≤ X
  length : s.length ≤ X

variable {s : Frame} {X : ℕ}

namespace Major

theorem positive (r : Major s X) : 0 < X := Nat.lt_of_succ_lt (Nat.lt_of_succ_le r.base)

theorem extent (r : Major s X) (v : Kind) (j : ℕ) : s.H v (s.W v j) ≤ X^3 := by
  have z : s.factor v ≤ X := by
    cases v <;> first | exact r.length | exact r.positive
  rw [pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul r.ratio ((s.horizon v j).trans r.horizon)) z

theorem past (r : Major s X) (v : Kind) : s.K v ≤ X^2 := by
  rw [sq]
  cases v <;> first | exact Nat.zero_le _ | exact Nat.mul_le_mul r.horizon r.arity

theorem radix (r : Major s X) (v : Kind) (j : ℕ) :
    Anchor.radix (s.H v (s.W v j)) (s.K v) ≤ X^5 := by
  have a := r.extent v j
  have b := (r.past v).trans (Nat.pow_le_pow_right r.positive (show 2 ≤ 3 by decide))
  have c : 3 ≤ X^2 :=
    le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_left r.base _)
  rw [show 5 = 2+3 by decide,pow_add,Anchor.radix]
  exact le_trans (by omega : 2*s.H v (s.W v j)+s.K v ≤ 3*X^3)
    (Nat.mul_le_mul_right _ c)

theorem names (r : Major s X) (v : Kind) (j : ℕ) :
    Anchor.maxNames v.d s.C (s.H v (s.W v j)) (s.K v) ≤ X^22 := by
  have d : 2^v.d ≤ 4 := by cases v <;> decide
  have c : 2*s.C ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul r.base r.channels
  rw [show 22 = 2+5*4 by decide,pow_add,pow_mul]
  exact Nat.mul_le_mul c ((Nat.pow_le_pow_left (r.radix v j) _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos r.positive) d))

theorem occupied (r : Major s X) (v : Kind) (j : ℕ) :
    s.names v (s.W v j) ≤ X^22 := by
  cases v
  · have a : 2*s.C ≤ X^2 := by rw [sq]; exact Nat.mul_le_mul r.base r.channels
    have b : 3 ≤ X^2 := le_trans (show 3 ≤ 2^2 by decide) (Nat.pow_le_pow_left r.base _)
    have y := Nat.mul_le_mul b (Nat.mul_le_mul a (r.radix .short j))
    rw [← pow_add,← pow_add] at y
    exact y.trans (Nat.pow_le_pow_right r.positive (by decide))
  · exact r.names .pair j
  · exact r.names .upper j
  · exact r.names .lower j

theorem old (r : Major s X) (v : Kind) : s.C*s.K v+1 ≤ X^22 := by
  have u := Nat.mul_le_mul r.channels (r.past v)
  rw [← pow_succ'] at u
  change s.C*s.K v ≤ X^3 at u
  have p : 0 < X^3 := Nat.pow_pos r.positive
  have q : 2*X^3 ≤ X^4 := by rw [pow_succ' X 3]; exact Nat.mul_le_mul_right _ r.base
  exact le_trans (by omega : s.C*s.K v+1 ≤ X^4)
    (Nat.pow_le_pow_right r.positive (by decide))

end Major
end GMP.Queries.Levels
