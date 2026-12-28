import GMP.Queries.Levels.Volume

/-!
# Scalar generation and the common initial budget

The fixed charge includes every old slot at every opening. Only
the upper part of J3 reads previous thresholds at an opening.
-/

namespace GMP.Queries.Levels.Frame

variable {s : Frame} {v : Kind}

theorem weight_le (s : Frame) : s.C*s.k+1 ≤ s.weight := by
  have x := Nat.le_self_pow (show 4 ≠ 0 by decide) (s.k+2)
  have y : s.C*s.k+1 ≤ (s.C+1)*(s.k+2) := by
    rw [Nat.succ_mul,Nat.mul_add]
    omega
  have coeff : s.C+1 ≤ 12*(s.C+1) := by omega
  exact (y.trans (Nat.mul_le_mul coeff x)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos s.posA))

theorem factor_pos (p : 0 < s.length) (v : Kind) : 0 < s.factor v := by
  cases v <;> first | exact p | exact Nat.zero_lt_one

theorem time (s : Frame) (v : Kind) : s.T*s.factor v ≤ s.volume v := by
  have x := Nat.le_mul_of_pos_right s.T s.posT
  have y := x.trans (Nat.le_mul_of_pos_right _ s.posP)
  cases v <;> simp only [factor,volume,Nat.mul_one] <;> first | exact le_rfl | exact x | exact y

theorem now (p : 0 < s.length) (v : Kind) :
    s.T*(s.C*s.D v+1) ≤ s.fixed v := by
  have z : s.C*s.D v+1 ≤ (s.C*s.k+1)*s.factor v := by
    rw [D,Nat.succ_mul,← Nat.mul_assoc]
    exact Nat.add_le_add_left (factor_pos p v) _
  calc
    _ ≤ s.T*((s.C*s.k+1)*s.factor v) := Nat.mul_le_mul_left _ z
    _ = (s.C*s.k+1)*(s.T*s.factor v) := Nat.mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul s.weight_le (s.time v)

theorem horizon_le (p : 0 < s.length) (v : Kind) : s.T ≤ s.fixed v :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (now p v)

theorem history (p : 0 < s.length) (v : Kind) (w : ℕ) :
    s.T/w*(s.C*s.K v+1) ≤ s.fixed v := by
  refine (Nat.mul_le_mul_right _ (Nat.div_le_self s.T w)).trans ?_
  by_cases eq : v = .upper
  · subst v
    have z : s.C*s.K .upper+1 ≤ (s.C*s.k+1)*s.T := by
      rw [K,Nat.succ_mul,Nat.mul_comm s.T,← Nat.mul_assoc]
      exact Nat.add_le_add_left s.posT _
    calc
      _ ≤ s.T*((s.C*s.k+1)*s.T) := Nat.mul_le_mul_left _ z
      _ = (s.C*s.k+1)*(s.T*s.T) := Nat.mul_left_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul s.weight_le (Nat.le_mul_of_pos_right _ s.posP)
  have zero : s.K v = 0 := by cases v <;> first | rfl | contradiction
  rw [zero,mul_zero,zero_add,mul_one]
  exact horizon_le p v

theorem fits (p : 0 < s.length) {j m h B : ℕ} {q : Epoch.Quote} {a : Epoch.Ledger}
    (child : a.width = s.W v j)
    (space : (s.layout v (s.W v (j+1)) m h).E.capacity q.a ≤ B)
    (big : s.fixed v ≤ B) :
    Epoch.Fits q (s.layout v (s.W v (j+1)) m h) a B s.T := by
  refine ⟨?_,s.horizon _ _,space,(now p v).trans big,(history p v _).trans big,?_⟩
  · rw [child]
    exact s.nested v j
  · rw [child]
    exact (s.copies v j).trans big

end GMP.Queries.Levels.Frame
