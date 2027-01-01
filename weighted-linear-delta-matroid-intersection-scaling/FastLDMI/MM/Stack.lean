import FastLDMI.MM.Code

/-!
Building all loop bounds. Divide the size parameter by the fixed base until
it is smaller than the base. On the way out, multiply the three stored
lengths by their fixed radices and link the new frame to its predecessor.
Neither logarithm nor exponentiation is a run-time primitive.
-/

namespace FastLDMI.MM

structure Dimensions (a b c : Nat) where
  height : Nat
  stack : Stack a b c height

namespace Dimensions

variable {a b c q : Nat}

/-- A terminal tag, a zero height and two slots in the initial pair. -/
def base (a b c : Nat) : Result (Dimensions a b c) :=
  ⟨⟨0,.tip⟩, 1 + 1 + 2⟩

/-- A single multiply by the fixed radix. -/
def advance {d h : Nat} (x : Bound (d^h)) : Result (Bound (d^(h+1))) :=
  ⟨⟨x.length * d, by rw [x.correct, Nat.pow_succ]⟩,1⟩

/-- Load the height and stack reference, compute the three new lengths
and increment the height. Write a node (tag, three lengths and parent)
and the new pair (height and reference). -/
def push (x : Dimensions a b c) : Result (Dimensions a b c) :=
  let p := x.stack
  let i := (Code.rows (F := Nat)).run p
  let j := (Code.cols (F := Nat)).run p
  let k := (Code.mid (F := Nat)).run p
  let u := advance i.value
  let v := advance j.value
  let w := advance k.value
  ⟨⟨x.height + 1,.node u.value v.value w.value p⟩,
    2 + i.cost + j.cost + k.cost + u.cost + v.cost + w.cost + 1 + 5 + 2⟩

@[simp] theorem push_height (x : Dimensions a b c) :
    (push x).value.height = x.height + 1 := rfl

@[simp] theorem push_cost (x : Dimensions a b c) : (push x).cost = 22 := by
  simp only [push, Code.run_eq, Code.work, advance]

/-- Compare and branch. Each recursive descent has a division and a call.
On return, bind the prior frame and push its successor. -/
def build (a b c q : Nat) (hq : 2 ≤ q) (n : Nat) : Result (Dimensions a b c) :=
  if h : n < q then
    let z := base a b c
    let w := push z.value
    ⟨w.value, 1 + 1 + z.cost + 1 + w.cost⟩
  else
    let z := build a b c q hq (n / q)
    let w := push z.value
    ⟨w.value, 1 + 1 + 1 + 1 + z.cost + 1 + w.cost⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hq

theorem build_cost (hq : 2 ≤ q) (n : Nat) :
    (build a b c q hq n).cost = 2 + 27 * (build a b c q hq n).value.height := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · simp [base]
    · simp only [push_height, push_cost, Nat.mul_succ]
      have := ih (n / q) (Nat.div_lt_self (by omega) hq)
      omega

theorem build_height (hq : 2 ≤ q) {n : Nat} (hn : 1 ≤ n) :
    let h := (build a b c q hq n).value.height
    n < q ^ h ∧ q ^ h ≤ q*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · simp only [push_height, base, Nat.zero_add, Nat.pow_one]
      exact ⟨by assumption, Nat.le_mul_of_pos_right _ hn⟩
    · rename_i h
      have hq' : 0 < q := by omega
      have hdiv : 1 ≤ n / q := (Nat.le_div_iff_mul_le hq').mpr (by simp; omega)
      obtain ⟨hlo,hhi⟩ := ih (n / q) (Nat.div_lt_self hn hq) hdiv
      let d := (build a b c q hq (n / q)).value.height
      change n < q^(d+1) ∧ q^(d+1) ≤ q*n
      rw [Nat.pow_succ]
      refine ⟨(Nat.div_lt_iff_lt_mul hq').mp hlo, ?_⟩
      calc
        _ ≤ q * (n / q) * q := Nat.mul_le_mul_right _ hhi
        _ = q * ((n / q) * q) := Nat.mul_assoc _ _ _
        _ ≤ q * n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n q)

end Dimensions
end FastLDMI.MM
