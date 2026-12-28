import GMP.Queries.Schedule.Span
import GMP.Outer.Powers

/-!
# The four bounds as checked scalar arithmetic

A block of static code is specialized by kind. Every product of
two computed quantities, including powers of fixed degree, has
its scalar derivation.
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels
open Keys (Bit)

/-- The returned indices are W, F, N, H, K and D. -/
abbrev Sizes := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ
abbrev Raw := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ

def sizes (s : Frame) (v : Kind) (w : ℕ) : Sizes :=
  ((w,s.F,s.names v w),s.H v w,s.K v,s.D v)

def multiplicity (v : Kind) (ℓ : ℕ) : ℕ :=
  match v with
  | .short => ℓ
  | _ => 1

def pastFactor (v : Kind) (n : ℕ) : ℕ :=
  match v with
  | .upper => n
  | _ => 0

def exponent (v : Kind) : ℕ :=
  match v with
  | .short => 1
  | .lower => 4
  | _ => 2

def multiple (v : Kind) : ℕ :=
  match v with
  | .short => 3
  | _ => 1

def calculate (v : Kind) (x : Raw) : Run Sizes :=
  let f := multiplicity v x.1.2.2
  Cost.bind (Cost.mul x.2.2.1 x.2.1) fun a =>
  Cost.bind (Cost.mul a f) fun H =>
  Cost.bind (Cost.mul (pastFactor v x.2.2.2) x.1.2.1) fun K =>
  Cost.bind (Cost.mul x.1.2.1 f) fun D =>
  Cost.bind (Cost.mul 2 H) fun c =>
  Cost.bind (Cost.add c K) fun r =>
  Cost.bind (Outer.power (exponent v) r) fun y =>
  Cost.bind (Cost.mul 2 x.1.1) fun z =>
  Cost.bind (Cost.mul z y) fun n =>
  Cost.bind (Cost.mul (multiple v) n) fun N =>
  Cost.bind (Outer.power 16 x.2.2.1) fun F =>
  ret ((x.2.1,F,N),H,K,D)

theorem calculate_expr (v : Kind) : Expr Bit (calculate v) := by
  unfold calculate
  cases v <;> simp only [multiplicity,pastFactor,exponent] <;>
    certify_cost [Outer.exprPower (F := Bit) 1,Outer.exprPower (F := Bit) 2,
      Outer.exprPower (F := Bit) 4,Outer.exprPower (F := Bit) 16]

theorem calculate_spec (s : Frame) (v : Kind) (w : ℕ) :
    let p := calculate v ((s.C,s.k,s.length),w,s.A,s.T)
    p.1 = sizes s v w ∧ p.2 ≤ 100 := by
  have h := Outer.ticks_bound 16
  have t := (Outer.ticks_bound (exponent v)).trans
    (show 4*exponent v ≤ 16 by cases v <;> decide)
  simp only [calculate,Cost.bind,Cost.mul,Cost.add,Outer.power_eq,ret]
  refine ⟨?_,by omega⟩
  cases v <;>
    simp [sizes,multiplicity,pastFactor,multiple,exponent,Frame.H,Frame.K,Frame.D,
      Frame.F,Frame.factor,Frame.names,Kind.d,Anchor.maxNames,Anchor.radix]

def compute (v : Kind) (j : ℕ) (x : Packet) : Run Sizes :=
  Cost.bind (factors v j x) fun a => calculate v (x.1,a)

theorem compute_checked (v : Kind) (j : ℕ) : Checked Bit (compute v j) := by
  have t : Scalar Bit Packet := by certify_cost
  change Checked Bit (compute v j)
  certify_cost [factors_checked v j,calculate_expr v]

theorem compute_spec (s : Frame) (v : Kind) (j L h : ℕ) :
    let p := compute v j (packet s L h)
    p.1 = sizes s v (s.W v j) ∧ p.2 ≤ 118+8*s.top+4*s.step := by
  obtain ⟨a,b⟩ := factors_spec s v j L h
  obtain ⟨e,q⟩ := calculate_spec s v (s.W v j)
  simp only [compute,Cost.bind,a]
  refine ⟨e,?_⟩
  have d := Nat.add_le_add_right (Nat.add_le_add b q) 1
  exact d.trans (by omega)

end GMP.Queries.Schedule
