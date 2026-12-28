import GMP.Queries.Levels.Slots
import GMP.Queries.Levels.Magnitude

/-!
# A fixed walk depth and a logarithmic working width

The exponent z is a constant such that the external scalar data
are at most 2^(w*z). Internal slot names also include a fixed
number of levels of occurrence addresses.
-/

namespace GMP.Queries.Levels

def digits (z : ℕ) := 256*(z*22)
def magnitude (w z : ℕ) := 2^(w*z)
def bitCount (z j w : ℕ) := w*(z*22)+(2*digits z+1)*j+4

variable {z w j m n L : ℕ} {s : Frame}

theorem factor_bound (a : ℕ) : factor a ≤ 2^(2*a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 2*(a+1)+1 = 2*a+1+2 by omega,pow_add]
    unfold factor at ih ⊢
    rw [Marks.capacity]
    norm_num
    omega

theorem growth (z j : ℕ) : GMP.Structures.Poly (bitCount z j) :=
  ((GMP.Structures.Poly.arg.mul (.const (z*22))).add (.const ((2*digits z+1)*j))).add (.const 4)

theorem static_depth (e : s.step = stride w) (z : ℕ) :
    (magnitude w z)^22 ≤ s.F^(digits z) := by
  rw [magnitude,← pow_mul,Frame.F,Frame.A,e,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ stride w*4096*z*22 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (covers w))
    _ = _ := by unfold digits; ring

theorem encoded (w z j : ℕ) : magnitude w z ^ 22 ≤ 2^bitCount z j w := by
  rw [magnitude,← pow_mul,bitCount,Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem count_width (q : n ≤ magnitude w z) (e : m ≤ slots (digits z) n j) :
    m*8+1 ≤ 2^bitCount z j w := by
  have b := e.trans (Nat.mul_le_mul q (Nat.pow_le_pow_left (factor_bound (digits z)) j))
  rw [magnitude,← pow_mul,← pow_add] at b
  have a : w*z+(2*digits z+1)*j ≤ w*(z*22)+(2*digits z+1)*j := by
    rw [← Nat.mul_assoc]; omega
  let r := w*(z*22)+(2*digits z+1)*j
  have x : m ≤ 2^r := b.trans (Nat.pow_le_pow_right (by decide) a)
  have t : 0 < 2^r := Nat.pow_pos (by decide)
  change _ ≤ 2^(r+4)
  rw [pow_add,show (2:ℕ)^4 = 16 by decide]
  omega

theorem Major.room (a : Major s (magnitude w z)) (q : n ≤ magnitude w z)
    (e : m ≤ slots (digits z) n j) (u : L ≤ magnitude w z) (v : Kind) (i : ℕ) :
    Anchor.Room v.d (bitCount z j w) m s.C L (s.H v (s.W v i)) (s.K v) := by
  have c : 2^(v.d+1) ≤ 8 := by cases v <;> decide
  refine ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ c) 1).trans (count_width q e),
    ?_,(a.names v i).trans (encoded _ _ _)⟩
  have h := Nat.mul_le_mul a.channels u
  rw [← sq] at h
  exact (h.trans (Nat.pow_le_pow_right a.positive (show 2 ≤ 22 by decide))).trans
    (encoded _ _ _)

end GMP.Queries.Levels
