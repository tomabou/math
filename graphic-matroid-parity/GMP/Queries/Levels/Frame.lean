import GMP.Queries.Levels.Dyadic
import GMP.Queries.Epoch.Quote

/-!
# The four geometric bounds

Short lengths use the noncrossing bound on the actually occupied
pairs of coordinates. Both intermediate ranges have a quadratic
level. The last range adds quartic levels on shorter intervals.
-/

namespace GMP.Queries.Levels

inductive Kind where
  | short
  | pair
  | upper
  | lower
  deriving DecidableEq

def Kind.d : Kind → ℕ
  | .lower => 2
  | _ => 1

/-- Static numerical data for one family of depths.
    The common step is an exponent. The time ratio is 2^step. -/
structure Frame where
  C : ℕ
  k : ℕ
  top : ℕ
  step : ℕ
  length : ℕ

namespace Frame

def T (s : Frame) := 2^s.top
def P (s : Frame) := 2^half s.top
def A (s : Frame) := 2^s.step
def F (s : Frame) := s.A^16

def path (s : Frame) : Kind → Ladder
  | .upper => ⟨half s.top,s.top,s.step,half_lt _⟩
  | .lower => ⟨0,half s.top,s.step,Nat.zero_le _⟩
  | _ => ⟨0,s.top,s.step,Nat.zero_le _⟩

def W (s : Frame) (v : Kind) (j : ℕ) := (s.path v).width j

def factor (s : Frame) : Kind → ℕ
  | .short => s.length
  | _ => 1

def D (s : Frame) (v : Kind) := s.k*s.factor v

def K (s : Frame) : Kind → ℕ
  | .upper => s.T*s.k
  | _ => 0

def H (s : Frame) (v : Kind) (w : ℕ) := s.A*w*s.factor v

def names (s : Frame) (v : Kind) (w : ℕ) :=
  match v with
  | .short => 3*(2*s.C*Anchor.radix (s.H .short w) 0)
  | _ => Anchor.maxNames v.d s.C (s.H v w) (s.K v)

def layout (s : Frame) (v : Kind) (w m h : ℕ) : Epoch.Layout :=
  ⟨⟨m,s.F,s.names v w,h⟩,s.A,w,s.C*s.D v,s.C*s.K v⟩

def volume (s : Frame) : Kind → ℕ
  | .short => s.T*s.length
  | .pair => s.T*s.T
  | _ => s.T*s.T*s.P

def weight (s : Frame) := 12*(s.C+1)*(s.k+2)^4*s.A^21
def fixed (s : Frame) (v : Kind) := s.weight*s.volume v

theorem posT (s : Frame) : 0 < s.T := Nat.pow_pos (by decide)
theorem posP (s : Frame) : 0 < s.P := Nat.pow_pos (by decide)
theorem posA (s : Frame) : 0 < s.A := Nat.pow_pos (by decide)
theorem posF (s : Frame) : 0 < s.F := Nat.pow_pos s.posA

theorem lower (s : Frame) : s.T ≤ s.P*s.P := square _
theorem upper (s : Frame) : s.P*s.P ≤ 2*s.T := square_le _
theorem plen (s : Frame) : s.P ≤ s.T := Nat.pow_le_pow_right (by decide) (half_lt _)

theorem choice (s : Frame) (v : Kind) : (s.path v).step = s.step := by cases v <;> rfl

theorem nested (s : Frame) (v : Kind) (j : ℕ) :
    Epoch.Nested s.A (s.W v (j+1)) (s.W v j) := by
  have x := (s.path v).nested j
  rwa [Ladder.branch,s.choice] at x

theorem horizon (s : Frame) (v : Kind) (j : ℕ) : s.W v j ≤ s.T := by
  refine ((s.path v).inside j).2.trans ?_
  cases v
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact s.plen

theorem over (s : Frame) (j : ℕ) : s.P ≤ s.W .upper j := ((s.path .upper).inside j).1
theorem under (s : Frame) (j : ℕ) : s.W .lower j ≤ s.P := ((s.path .lower).inside j).2

theorem old_start (s : Frame) : s.W .upper 0 = s.P := (s.path .upper).floor

theorem floor (s : Frame) {v : Kind} (a : v ≠ .upper) : s.W v 0 = 1 := by
  rw [W,Ladder.floor]
  cases v <;> first | rfl | contradiction

theorem cap (s : Frame) {j : ℕ} (h : s.top ≤ s.step*j) :
    s.W .short j = s.T ∧ s.W .pair j = s.T ∧ s.W .upper j = s.T ∧ s.W .lower j = s.P :=
  ⟨(s.path .short).cap h,(s.path .pair).cap h,(s.path .upper).cap h,
    (s.path .lower).cap ((half_lt s.top).trans h)⟩

theorem future (s : Frame) (v : Kind) (w : ℕ) : w*s.D v*s.A ≤ s.k*s.H v w := by
  unfold D H
  exact le_of_eq (by ac_rfl)

end Frame
end GMP.Queries.Levels
