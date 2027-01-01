import FastLDMI.Blocking.Pipe.Scalar.Allowance

/-! Preparing an independent run. Count the input by a pointer walk, allocate a zeroed cache by a row-axis sweep, and copy only the requested list prefix. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {script : Script X K D W w₀.stack}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

open Control

def lengthRun : List P → MM.Result ℕ
  | [] => ⟨0,test1 + returnArgs 1⟩
  | _::xs =>
    let b := lengthRun xs
    ⟨b.value+1,test1+fetch1+sendArgs 1+arith1+returnArgs 1+b.cost⟩

@[simp] theorem length_value (xs : List P) : (lengthRun xs).value = xs.length := by
  induction xs <;> simp_all [lengthRun]

theorem length_time (xs : List P) : (lengthRun xs).cost ≤ 8*xs.length+3 := by
  induction xs with
  | nil => rw [lengthRun];exact le_rfl
  | cons x xs ih =>
    rw [lengthRun]
    change 7+(lengthRun xs).cost ≤ _
    simp only [List.length_cons]
    omega

def copyBefore : ℕ → List P → MM.Result (List P)
  | 0,_ => ⟨[],test1 + returnArgs 1⟩
  | _+1,[] => ⟨[],test1+test1 + returnArgs 1⟩
  | n+1,x::xs =>
    let b := copyBefore n xs
    ⟨x::b.value,test1+test1+arith1+2*fetch1+sendArgs 2+push1+returnArgs 1+b.cost⟩

@[simp] theorem copy_value (xs : List P) (n : ℕ) :
    (copyBefore n xs).value = xs.take n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp [copyBefore,ih]

theorem copy_time (xs : List P) (n : ℕ) :
    (copyBefore n xs).cost ≤ 14*xs.length+4 := by
  induction xs generalizing n with
  | nil => cases n <;> first | exact le_rfl | exact (by decide : 3 ≤ 4)
  | cons x xs ih =>
    cases n with
    | zero => exact (show 3 ≤ 4 by decide).trans (Nat.le_add_left ..)
    | succ n =>
      rw [copyBefore]
      change 13+(copyBefore n xs).cost ≤ _
      simp only [List.length_cons]
      have := ih n
      omega

def freshCache (K : Type) [Field K] [DecidableEq K] (axis : Axis I) :
    Code K (20*(axis.len+1)) (fun _ : Unit => (∅ : Finset I)) := by
  clear bound
  refine Code.asFunction (Code.cap (Code.mask axis (Code.atom (.flag false))) ?_) ?_
  · simp only [Micro.Atom.time];ring_nf;omega
  intro x;ext;simp

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
