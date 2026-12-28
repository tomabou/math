import GMP.Queries.Levels.Names

/-!
# Summing name counts over child activations

The parent interval contributes its names at the frequency of
its children. This is why a first power of the fanout appears
in addition to that used in the quantiles.
-/

namespace GMP.Queries.Levels.Frame

theorem one (s : Frame) (v : Kind) (j : ℕ) :
    (s.T/s.W v j)*s.W v (j+1) ≤ s.A*s.T := by
  have h := (s.nested v j).ratio
  exact (Nat.mul_le_mul_left (s.T/s.W v j) h).trans (by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem low_cube (s : Frame) {w : ℕ} (e : w ≤ s.P) : w^3 ≤ 2*s.T*s.P := by
  calc
    _ ≤ s.P^3 := Nat.pow_le_pow_left e _
    _ = s.P*s.P*s.P := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ s.upper

theorem each (s : Frame) (v : Kind) (j : ℕ) :
    (s.T/s.W v j)*s.area v (s.W v (j+1)) ≤ (2*s.A)*s.volume v := by
  have h := s.one v j
  have a : s.A*s.T ≤ 2*s.A*s.T := Nat.mul_le_mul_right _ (by omega)
  cases v with
  | short =>
    change _*(s.W .short (j+1)*s.length) ≤ _*(s.T*s.length)
    rw [← Nat.mul_assoc,← Nat.mul_assoc (2*s.A)]
    exact Nat.mul_le_mul_right _ (h.trans a)
  | pair =>
    change _*(s.W .pair (j+1))^2 ≤ _*(s.T*s.T)
    rw [sq,← Nat.mul_assoc,← Nat.mul_assoc (2*s.A)]
    exact Nat.mul_le_mul (h.trans a) (s.horizon _ _)
  | upper =>
    have lim : s.T/s.W .upper j ≤ s.P := by
      have x := Nat.div_mul_le_self s.T (s.W .upper j)
      have y := Nat.mul_le_mul_left s.P (s.over j)
      exact Nat.le_of_mul_le_mul_right (x.trans (s.lower.trans y)) (s.nested .upper j).child
    have v := Nat.mul_le_mul_right (s.T^2) lim
    refine v.trans ?_
    change s.P*s.T^2 ≤ 2*s.A*(s.T*s.T*s.P)
    rw [sq,Nat.mul_comm s.P]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.posA)
  | lower =>
    change _*(s.W .lower (j+1))^4 ≤ _*(s.T*s.T*s.P)
    have k := s.low_cube (s.under (j+1))
    rw [pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul h k).trans_eq (by ring)

theorem copies (s : Frame) (v : Kind) (j : ℕ) :
    (s.T/s.W v j)*(s.names v (s.W v (j+1))*s.F) ≤ s.fixed v := by
  refine le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right s.F (s.names_le v (j+1)))) ?_
  calc
    _ = s.coefficient*s.F*((s.T/s.W v j)*s.area v (s.W v (j+1))) := by ac_rfl
    _ ≤ s.coefficient*s.F*(2*s.A*s.volume v) := Nat.mul_le_mul_left _ (s.each v j)
    _ = s.fixed v := by unfold fixed coefficient F density weight; ring

end GMP.Queries.Levels.Frame
