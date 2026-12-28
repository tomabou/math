import GMP.Constants.Prepare

/-!
# Scalar initialization tests

The coefficient at depth `d` has base-four expansion consisting of `d`
copies of 2. Specialization below uses only the symbolic proof. The
small tuple test also checks the order of the emitted events.
-/

namespace GMP.Execution.Constants.Tests

/-- Closed form of the calendar recurrence `u 0 = 0`, `u (d+1) = 4*u d + 2`. -/
def u (d : ℕ) := 2*(4^d-1)/3

private theorem size_u (d : ℕ) : (u d).size = 2*d := by
  have eq (n : ℕ) : 3*u n + 2 = 2*4^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold u at *
      rw [Nat.pow_succ]
      omega
  induction d with
  | zero => rfl
  | succ d ih =>
    have step : u (d+1) = Nat.bit false (Nat.bit true (u d)) := by
      have h := eq d
      have g := eq (d+1)
      rw [Nat.pow_succ] at g
      rw [Nat.bit_false_apply,Nat.bit_true_apply]
      omega
    have pos : Nat.bit true (u d) ≠ 0 := Nat.bit_ne_zero_iff.mpr (fun _ => rfl)
    have nz : Nat.bit false (Nat.bit true (u d)) ≠ 0 :=
      Nat.bit_ne_zero_iff.mpr (fun e => (pos e).elim)
    rw [step,Nat.size_bit nz,Nat.size_bit pos,ih,Nat.mul_succ]

variable (F : Type) [Field F] [DecidableEq F]

private theorem calendar_at (d : ℕ) :
    budget [u d] = 4*(2*d)+1 ∧
    literals (loadPool F [u d]) = [] ∧
    (loadPool F [u d]).eval () = (((),u d),loadEvents [u d]) ∧
    ((loadPool F [u d]).eval ()).2.length = 4*(2*d)+1 := by
  have cost : budget [u d] = 4*(2*d)+1 := by simp [budget,size_u]
  refine ⟨cost,loadPool_clean _ _,loadPool_eval _ _,?_⟩
  rw [loadPool_eval,loadEvents_length,cost]

/-- The fixed depth is `32 * 22 * 256`. -/
theorem calendar :
    budget [u 180224] = 4*360448+1 ∧
    literals (loadPool F [u 180224]) = [] ∧
    (loadPool F [u 180224]).eval () = (((),u 180224),loadEvents [u 180224]) ∧
    ((loadPool F [u 180224]).eval ()).2.length = 4*360448+1 :=
  calendar_at F 180224

/-- Natural subtraction makes the order of the tuple observable. -/
private def subtract : Code F (ℕ × ℕ) ℕ :=
  .observe (.idx .sub (.fst .arg) (.snd .arg))

def raw : Code F Unit ℕ :=
  .input (.take (.pair .index .index) (.lit (.pair .index .index) (5,2))) (subtract F)

def loaded : Code F Unit ℕ :=
  .pipe (loadPool F [5,2]) (.input (.comp (.split .snd .arg) .swap) (subtract F))

/-- Each digit contributes a doubling and an addition of the low bit. -/
def expected : List Event :=
  let digit : List Event := [.assign,.arithmetic,.assign,.arithmetic]
  [.assign] ++ digit ++ digit ++ [.assign] ++ digit ++ digit ++ digit

#guard literals (raw Unit) == [5,2]
#guard literals (loaded Unit) == []
#guard loadEvents [5,2] == expected
#guard expected.length == 22

-- Kernel reduction runs the small programs with an arbitrary field.
example : (raw F).eval () = (3,[.arithmetic]) := rfl
example : (loadPool F [5,2]).eval () = ((((),2),5),expected) := rfl
example : (loaded F).eval () = (3,expected ++ [.assign,.arithmetic]) := rfl

end GMP.Execution.Constants.Tests
