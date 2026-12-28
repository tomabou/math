import GMP.Queries.Schedule.Calculate
import GMP.Queries.Channels.Rules

/-!
# Calendar lookups bounded by a common linear allowance

The clock is read from the environment, at the same date as the
scalar queries. No level-specific array of dates is necessary.
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels Channels
open Keys (Bit)

abbrev Clock (Z : Type) := Z → Run (Packet × ℕ)
abbrev Data := (Packet × ℕ) × Sizes

variable {Z : Type} {p : Clock Z} {v : Kind} {j : ℕ}

def fetch (p : Clock Z) (v : Kind) (j : ℕ) (z : Z) : Run (Z × Data) :=
  Cost.bind (p z) fun x =>
  Cost.bind (compute v j x.1) fun y => ret (z,x,y)

def header (p : Clock Z) (v : Kind) (j : ℕ) : Stack.Header Z :=
  fun z =>
  Cost.bind (fetch p v j z) fun u =>
  ret (u.1,u.2.2.1.2.1,u.2.2.1.2.2,u.2.1.1.2.2.2.2)

def size (p : Clock Z) (v : Kind) (j : ℕ) : Supply.Dimensions Z :=
  fun z =>
  Cost.bind (fetch p v j z) fun u =>
  ret (u.1,u.2.1.1.2.2.2.2,u.2.1.1.2.2.2.1,u.2.2.2.1,u.2.2.2.2.1)

def past (p : Clock Z) (v : Kind) (j : ℕ) : Shape Z :=
  fun z =>
  Cost.bind (fetch p v j z) fun u => ret (u.1,u.2.1.1.1.1,u.2.2.2.2.1)

def now (p : Clock Z) (v : Kind) (j : ℕ) : Shape Z :=
  fun z =>
  Cost.bind (fetch p v j z) fun u => ret (u.1,u.2.1.1.1.1,u.2.2.2.2.2)

def boundary (p : Clock Z) (v : Kind) (j : ℕ) : Stack.Selector Z :=
  fun z =>
  Cost.bind (fetch p v j z) fun u =>
  Cost.bind (Cost.add u.2.1.2 1) fun t =>
  Cost.bind (Cost.mod t u.2.2.1.1) fun r =>
  Cost.bind (Cost.eq r 0) fun a => ret (u.1,a)

def bits (p : Clock Z) (z : Z) : Run (Z × ℕ) :=
  Cost.bind (p z) fun u => ret (z,u.1.2.2.2.2)

theorem fetch_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (fetch p v j) := by
  certify_cost [compute_checked v j]

theorem header_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (header p v j) := by certify_cost [fetch_checked e v j]

theorem size_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (size p v j) := by certify_cost [fetch_checked e v j]

theorem past_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (past p v j) := by certify_cost [fetch_checked e v j]

theorem now_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (now p v j) := by certify_cost [fetch_checked e v j]

theorem boundary_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (boundary p v j) := by certify_cost [fetch_checked e v j]

theorem bits_checked (e : Expr Bit p) : Checked Bit (bits p) := by certify_cost

end GMP.Queries.Schedule
