import FastLDMI.Blocking.Pipe.Tier.ChordClaim

/-! # Point updates to the answer and the reservation mask -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}


theorem held_some {f : Option (List I)} (h : Held R U f) (m : ¬U ⊆ R) :
    ∃ xs, f = some xs ∧ xs.Pairwise (· > ·) ∧ xs.toFinset = U ∧ xs.length = U.card := by
  cases f with
  | none => exact (m h).elim
  | some xs =>
    have d : xs.Nodup := h.2.1.imp fun e => e.ne'
    exact ⟨xs,rfl,h.2.1,h.2.2,by rw [←h.2.2,List.toFinset_card_of_nodup d]⟩

def write (R : Finset I) : List I → Result (Finset I)
  | [] => ⟨R,readNode 0 + produce 1⟩
  | i::xs =>
    let z := write R xs
    ⟨insert i z.value,readNode 2 + callWith 2 + z.cost + store1 + produce 1⟩

theorem write_value (R : Finset I) (xs : List I) :
    (write R xs).value = R ∪ xs.toFinset := by
  induction xs with
  | nil => simp [write]
  | cons i xs ih =>
    rw [write,List.toFinset_cons]
    simp [ih]

theorem write_cost (R : Finset I) (xs : List I) : (write R xs).cost ≤ 4+18*xs.length := by
  induction xs with
  | nil => simp only [write,List.length_nil];scalar_charges
  | cons i xs ih => simp only [write,List.length_cons];scalar_charges

/-- Before descending under an addition, keep its bit in a local register.
The recursive call is free to change the mask. -/
def blocked (R : Finset I) (i : I) : Result Bool :=
  ⟨decide (i ∈ R),fetch1 + test1 + produce 1⟩

def insertOne (i : I) (b : Bool) (Q : Finset I) : Result (Finset I) :=
  if b then ⟨Q,test1 + produce 1⟩ else ⟨insert i Q,test1 + store1 + produce 1⟩

theorem insertOne_cost (i : I) (b : Bool) (Q : Finset I) : (insertOne i b Q).cost ≤ 8 := by
  cases b <;> simp [insertOne] <;> scalar_charges

theorem insertOne_value [Fintype I] (i : I) (R Q : Finset I) :
    (insertOne i (blocked R i).value Q).value = Q ∪ ({i} \ R) := by
  rw [←RestorePlan.takeRow_value]
  by_cases e : i ∈ R <;> simp [insertOne,blocked,RestorePlan.takeRow,e]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
