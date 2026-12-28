import GMP.Queries.Schedule.Assembly

/-!
# Common size checks for all the graph openings
-/

namespace GMP.Queries.Schedule

open Levels

structure Parameters (s : Frame) (L h M a : ℕ) : Prop where
  top : s.top ≤ h
  step : s.step ≤ h
  pos : 0 < s.length
  span : L ≤ 2^h
  channels : s.C ≤ 2^h
  nodes : ∀ v j, s.names v (s.W v j) ≤ s.F^a
  old : ∀ v, s.C*s.K v+1 ≤ 2^h
  space : ∀ {m}, m ≤ M → ∀ v j, Anchor.Room v.d h m s.C L (s.H v (s.W v j)) (s.K v)

variable {s : Frame} {z n w j L m a h M : ℕ}

theorem size_le (u : z ≤ magnitude w n) : z ≤ 2^bitCount n j w :=
  (u.trans (Nat.le_self_pow (by decide : 22 ≠ 0) _)).trans (encoded w n j)

theorem parameters (r : Major s (magnitude w z)) (p : 0 < s.length)
    (e : s.step = stride w) (q : n ≤ magnitude w z) (u : L ≤ magnitude w z) (j : ℕ) :
    Parameters s L (bitCount z j w) (slots (digits z) n j) (digits z) := by
  have top : 2^s.top ≤ 2^bitCount z j w := size_le r.horizon
  have ratio : 2^s.step ≤ 2^bitCount z j w := size_le r.ratio
  refine ⟨?_,?_,p,size_le u,size_le r.channels,fun v i => (r.occupied v i).trans
    (static_depth e z),fun v => (r.old v).trans (encoded w z j),fun x => r.room q x u⟩
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp top
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ratio

theorem Parameters.positive (p : Parameters s L h M a) (v : Kind) (j : ℕ) :
    0 < s.H v (s.W v j) :=
  Nat.mul_pos (Nat.mul_pos s.posA (s.nested v j).child) (Frame.factor_pos p.pos v)

end GMP.Queries.Schedule
