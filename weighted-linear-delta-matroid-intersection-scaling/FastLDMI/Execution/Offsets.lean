import FastLDMI.Execution.Ordinal

/-! # Reading a range into an array of index words

This is the order-preserving vector conversion for the special case of
a range. A counter produces each word and addresses its own target slot. -/

open LDMI
namespace FastLDMI.Cursor
open MM (Result)
variable {I J A B : Type} {n i : ℕ}

def copy : ℕ → ℕ → (ℕ → ℕ) → Result (ℕ → ℕ)
  | _,0,old => ⟨old,1+1+1+1⟩
  | i,n+1,old =>
    let z := copy (i+1) n (Function.update old i i)
    ⟨z.value,1+1+1+1+1+1+1+z.cost⟩

theorem copy_at (i n j : ℕ) (old : ℕ → ℕ) :
    (copy i n old).value j = if i ≤ j ∧ j < i+n then j else old j := by
  induction n generalizing i old with
  | zero => simp [copy]
  | succ n ih =>
    simp only [copy,ih,Function.update_apply]
    split_ifs <;> first | rfl | omega

theorem copy_time (i n : ℕ) (old : ℕ → ℕ) : (copy i n old).cost = 4 + 7*n := by
  induction n generalizing i old with
  | zero => rfl
  | succ n ih =>
    rw [copy]
    simp only [ih,Nat.mul_succ]
    omega

theorem vector_exact (a : Axis I) (old : ℕ → ℕ) :
    let r := copy 0 (width a) old
    (∀ i : Fin a.len, r.value i.val = number a ((Pulse.vector a.indices).val i)) ∧
       r.cost = (Pulse.vector a.indices).time := by
  dsimp only
  rw [Pulse.vector_val,Pulse.vector_time,copy_time,width_len]
  constructor
  · intro i
    rw [copy_at,if_pos ⟨Nat.zero_le _,by simpa using i.isLt⟩]
    exact (position a i.isLt).symm
  · exact congrArg (4+·) (Nat.mul_comm _ _)

end FastLDMI.Cursor
