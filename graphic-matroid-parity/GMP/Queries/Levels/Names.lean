import GMP.Queries.Levels.Frame

/-!
# Capacity contributed by a single interval
-/

namespace GMP.Queries.Levels.Frame

def density (s : Frame) := (s.k+2)*s.A
def coefficient (s : Frame) := 6*(s.C+1)*s.density^4

def area (s : Frame) (v : Kind) (w : ℕ) :=
  match v with
  | .short => w*s.length
  | .pair => w^2
  | .upper => s.T^2
  | .lower => w^4

theorem density_pos (s : Frame) : 0 < s.density :=
  Nat.mul_pos (by omega) s.posA

theorem density_le (s : Frame) : 2*s.A ≤ s.density :=
  Nat.mul_le_mul_right _ (by omega : 2 ≤ s.k+2)

theorem short_names (s : Frame) (w : ℕ) :
    s.names .short w ≤ s.coefficient*s.area .short w := by
  change 3*(2*s.C*(2*(s.A*w*s.length)+0)) ≤ _
  rw [Nat.add_zero]
  calc
    _ = (6*s.C*(2*s.A))*(w*s.length) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.le_succ s.C))
        (s.density_le.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)))

theorem names_generic (s : Frame) {w peak : ℕ} {v : Kind} (ne : v ≠ .short)
    (cap : Anchor.radix (s.H v w) (s.K v) ≤ s.density*peak) :
    s.names v w ≤ s.coefficient*peak^(2^v.d) := by
  have e : s.names v w = 2*s.C*Anchor.radix (s.H v w) (s.K v)^(2^v.d) := by
    cases v <;> first | rfl | contradiction
  have d : 2^v.d ≤ 4 := by cases v <;> decide
  rw [e]
  refine le_trans (Nat.mul_le_mul (show 2*s.C ≤ 6*(s.C+1) by omega)
    (Nat.pow_le_pow_left cap (2^v.d))) ?_
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.density_pos d))

theorem pair_names (s : Frame) (w : ℕ) :
    s.names .pair w ≤ s.coefficient*s.area .pair w := by
  have cap : Anchor.radix (s.H .pair w) (s.K .pair) ≤ s.density*w := by
    simpa [Anchor.radix,H,factor,K,Nat.mul_assoc] using Nat.mul_le_mul_right w s.density_le
  exact s.names_generic (by decide : Kind.pair ≠ .short) cap

theorem lower_names (s : Frame) (w : ℕ) :
    s.names .lower w ≤ s.coefficient*s.area .lower w := by
  have cap : Anchor.radix (s.H .lower w) (s.K .lower) ≤ s.density*w := by
    simpa [Anchor.radix,H,factor,K,Nat.mul_assoc] using Nat.mul_le_mul_right w s.density_le
  exact s.names_generic (by decide : Kind.lower ≠ .short) cap

theorem upper_names (s : Frame) {w : ℕ} (h : w ≤ s.T) :
    s.names .upper w ≤ s.coefficient*s.area .upper w := by
  have cap : Anchor.radix (s.H .upper w) (s.K .upper) ≤ s.density*s.T := by
    simp only [Anchor.radix,H,K,factor,Nat.mul_one,density]
    have a := Nat.mul_le_mul_left s.A h
    have b := Nat.le_mul_of_pos_left (s.T*s.k) s.posA
    calc
      _ ≤ 2*(s.A*s.T)+s.A*(s.T*s.k) := Nat.add_le_add (Nat.mul_le_mul_left _ a) b
      _ = _ := by ring
  exact s.names_generic (by decide : Kind.upper ≠ .short) cap

theorem names_le (s : Frame) (v : Kind) (j : ℕ) :
    s.names v (s.W v j) ≤ s.coefficient*s.area v (s.W v j) := by
  cases v
  · exact s.short_names _
  · exact s.pair_names _
  · exact s.upper_names (s.horizon _ _)
  · exact s.lower_names _

end GMP.Queries.Levels.Frame
