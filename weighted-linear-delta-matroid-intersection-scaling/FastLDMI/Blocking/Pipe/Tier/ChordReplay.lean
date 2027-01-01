import FastLDMI.Blocking.Pipe.Tier.ChordInsert

/-! # The paid reverse reconstruction program -/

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

open RestorePlan
variable [Fintype I]


/-- Each node is examined once. At a fresh reservation, set the
corresponding mask bits, scan the held list, and keep its answer list
for the final insertions. -/
def replay (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (t : ℕ → Option I) (w : Bins I) :
    LayoutPlan I K → Finset I → Result (Finset I)
  | .base i j,R =>
    let z := invoke (clearCode K o.axis) ()
    let u := takeRow i R z.value
    let v := takeRow j R u.value
    ⟨v.value,readNode 2 + callWith 1 + z.cost + 2*callWith 3 + u.cost + v.cost + produce 1⟩
  | .add i q,R =>
    let bit := blocked R i
    let u := replay o δ A t w q R
    let v := insertOne i bit.value u.value
    ⟨v.value,readNode 2 + callWith 2 + bit.cost + callWith 7 +
      u.cost + callWith 3 + v.cost + produce 1⟩
  | .put a H x q,R =>
    let y := claim w (t a) R
    let k := readNode 4 + fetch1 + callWith 3 + y.cost + readNode 1
    match y.value with
    | none =>
      let z := replay o δ A t w q R
      ⟨z.value,k + callWith 7 + z.cost + produce 1⟩
    | some js =>
      let v := write R js
      let d := descend δ A H js x
      let z := replay o δ A t w q v.value
      let u := write z.value d.value
      ⟨u.value,k + callWith 2 + v.cost + callWith 5 + d.cost +
        callWith 7 + z.cost + callWith 2 + u.cost + produce 1⟩

theorem replay_base (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (t : ℕ → Option I) (w : Bins I) (i j : I) (R : Finset I) :
    (replay o δ A t w (.base i j) R).cost ≤ 1000*(o.axis.len+1) :=
  outward_base o δ A R R id i j

theorem replay_add (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (t : ℕ → Option I) (w : Bins I) (i : I) (q : LayoutPlan I K) (R : Finset I) :
    (replay o δ A t w (.add i q) R).cost ≤ 300 + (replay o δ A t w q R).cost := by
  have c := insertOne_cost i (blocked R i).value (replay o δ A t w q R).value
  simp only [replay,blocked] at c ⊢
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
