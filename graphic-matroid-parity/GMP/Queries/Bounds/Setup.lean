import GMP.Queries.Bounds.Fit

/-!
# Charging the setup of the common calendar

The horizon is the first round after the possible last success,
including the unused transition at a cap.
-/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Shell.Meta Levels
open Keys (Bit)

variable {n m ℓ p w : ℕ}

abbrev Args := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Header := (ℕ × ℕ) × Schedule.Packet

def count (z : ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.mul 14 z.2) fun e =>
  Cost.bind (Cost.mul 6 z.1) fun v =>
  Cost.bind (Cost.add e v) fun s => Cost.add s 6

def plan (z : ℕ × ℕ × ℕ × ℕ) : Run ℕ :=
  branch (Cost.eq z.2.2.2 0)
    (fun _ => Cost.bind (Cost.div z.1 z.2.1) fun k => Cost.add k 1)
    (fun _ => Cost.add z.2.2.1 1)

def horizon (n ℓ b code : ℕ) := if code = 0 then n/ℓ+1 else b+1

def readBits (n : ℕ) := Outer.bits n

theorem count_expr : Expr Bit count := by certify_cost
theorem plan_expr : Expr Bit plan := by certify_cost
theorem bits_checked : Checked Bit readBits :=
  Checked.output (Outer.checkedBits (F := Bit) (n := id) .arg) .snd

def start (x : Args) : Run Header :=
  Cost.bind (count (x.1,x.2.1)) fun rows =>
  Cost.bind (plan (x.1,x.2.2)) fun dates =>
  Cost.bind (Cost.frame readBits ((x.2.2.1,rows,dates),x.1)) fun z =>
  Cost.bind (Cost.mul 32 z.2) fun b =>
  Cost.bind (Cost.mul 2 b) fun y =>
  Cost.bind (Cost.mul 2 z.1.1) fun a =>
  Cost.bind (Cost.mul a y) fun C =>
  Cost.bind (Cost.add z.1.2.1 2) fun L =>
  Cost.frame (Schedule.make exponent 8192) ((z.1.2.1,b),(C,arity,z.1.1),z.1.2.2,z.2,L)

theorem start_checked : Checked Bit start := by
  unfold start
  certify_cost [count_expr,plan_expr,bits_checked,Schedule.make_checked exponent 8192]

theorem count_eq (n m : ℕ) : count (n,m) = (numRows n m,7) := by
  rw [row_eq]
  rfl

theorem plan_eq (n ℓ b code : ℕ) : (plan (n,ℓ,b,code)).1 = horizon n ℓ b code ∧
    (plan (n,ℓ,b,code)).2 ≤ 5 := by
  by_cases e : code = 0 <;> simp [plan,branch,Cost.bind,Cost.div,Cost.add,Cost.eq,horizon,e]

def header (n m ℓ p : ℕ) : Header :=
  let w := Time.width n
  ((numRows n m,bits w),Schedule.packet (frame w ℓ p) (length n m) (Schedule.width exponent w))

theorem start_spec (n m ℓ b code : ℕ) :
    let p := horizon n ℓ b code
    let z := start (n,m,ℓ,b,code)
    z.1 = header n m ℓ p ∧ z.2 ≤ 49+9*Time.width n+9*Levels.height p := by
  obtain ⟨u,v⟩ := plan_eq n ℓ b code
  obtain ⟨t,c⟩ := Outer.bits_spec n
  obtain ⟨eq,cost⟩ := Schedule.make_spec (channels (Time.width n) ℓ) arity
    (horizon n ℓ b code) (Time.width n) ℓ (length n m) exponent 8192
  unfold channels bits length at eq cost
  simp only [start,Cost.bind,count_eq,u,Cost.frame,readBits,t,Cost.mul,Cost.add,eq]
  exact ⟨rfl,by omega⟩

end GMP.Queries.Bounds
