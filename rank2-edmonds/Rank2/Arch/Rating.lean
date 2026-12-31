import Rank2.Machine
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A common scale for rational bit lengths and the lengths of
rational expressions. A scale only certifies sizes. The program has
no instruction to inspect any of these witnesses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

structure Rating (K : Type) [Field K] where
  char : CharZero K
  cost : K → ℕ
  valid : ℕ → K → Prop
  mono : ∀ {x b c}, valid b x → b ≤ c → valid c x
  zero : valid 0 0
  one : valid 0 1
  neg : ∀ {x b}, valid b x → valid b (-x)
  mul : ∀ {x y b c}, valid b x → valid c y → valid (b+c) (x*y)
  add : ∀ {x y b}, valid b x → valid b y → valid (b+1) (x+y)
  sum : ∀ {I : Type} {s : Finset I} {u : I → K} {b c : ℕ},
    (∀ i, valid b (u i)) → s.card ≤ 2^c → valid (b+c) (∑ i ∈ s, u i)
  repr : ∀ x, ∃ d, d ≠ 0 ∧ valid (cost x) d ∧ valid (cost x) (x*d)
  price : ∀ {x d b}, d ≠ 0 → valid b d → valid b (x*d) → cost x ≤ b+2

abbrev Gauge (K : Type) [Field K] := Option (Rating K)

variable {K : Type} [Field K]

def height (g : Gauge K) (x : K) : ℕ :=
  match g with
  | none => 0
  | some f => f.cost x

@[simp] theorem height_plain : height (none : Gauge K) = fun _ => 0 := rfl

def ValidScale (g : Gauge K) (b : ℕ) (x : K) : Prop :=
  ∀ f, g = some f → f.valid b x

namespace ValidScale
variable {g : Gauge K} {b c : ℕ} {x y : K}

theorem mono (hx : ValidScale g b x) (hc : b ≤ c) : ValidScale g c x :=
  fun f hf => f.mono (hx f hf) hc

theorem zero (g : Gauge K) {b : ℕ} : ValidScale g b 0 :=
  fun f _ => f.mono f.zero (Nat.zero_le _)

theorem one (g : Gauge K) {b : ℕ} : ValidScale g b 1 :=
  fun f _ => f.mono f.one (Nat.zero_le _)

theorem neg (hx : ValidScale g b x) : ValidScale g b (-x) :=
  fun f hf => f.neg (hx f hf)

theorem mul (hx : ValidScale g b x) (hy : ValidScale g c y) : ValidScale g (b+c) (x*y) :=
  fun f hf => f.mul (hx f hf) (hy f hf)

theorem add (hx : ValidScale g b x) (hy : ValidScale g b y) : ValidScale g (b+1) (x+y) :=
  fun f hf => f.add (hx f hf) (hy f hf)

theorem sum {I : Type} {s : Finset I} {u : I → K}
    (hu : ∀ i, ValidScale g b (u i)) (hc : s.card ≤ 2^c) : ValidScale g (b+c) (∑ i ∈ s, u i) :=
  fun f hf => f.sum (fun i => hu i f hf) hc

theorem pow (hx : ValidScale g b x) (n : ℕ) : ValidScale g (b*n) (x^n) := by
  induction n with
  | zero => simpa using one g (b := 0)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hx

theorem prod {I : Type} (s : Finset I) {u : I → K} (hu : ∀ i, ValidScale g b (u i)) :
    ValidScale g (b*s.card) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one g (b := 0)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.mul_succ, Nat.add_comm]
    exact (hu i).mul ih

end ValidScale
end Rank2
