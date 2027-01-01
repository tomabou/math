import FastLDMI.Blocking.Pipe.Tier.ChordReplay

/-! # One constant-time skip or a fresh class scan -/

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


theorem replay_skip (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (H : Finset I) (x : I → K) (q : LayoutPlan I K)
    (j : (claim w (t a) R).value = none) :
    (replay o δ A t w (.put a H x q) R).value = (replay o δ A t w q R).value ∧
    (replay o δ A t w (.put a H x q) R).cost ≤ 300 + (replay o δ A t w q R).cost := by
  have h := claim_cost w (t a) R
  simp only [replay,j]
  refine ⟨trivial,?_⟩
  scalar_charges

theorem replay_fetch (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (H : Finset I) (x : I → K) (q : LayoutPlan I K)
    (j : (claim w (t a) R).value = some xs) :
    (replay o δ A t w (.put a H x q) R).value =
      (replay o δ A t w q (R ∪ xs.toFinset)).value ∪ (descend δ A H xs x).value.toFinset ∧
    (replay o δ A t w (.put a H x q) R).cost ≤ 300 +
      (replay o δ A t w q (R ∪ xs.toFinset)).cost + xs.length*(220*(δ+1)) := by
  have h := claim_cost w (t a) R
  have u := write_cost R xs
  obtain ⟨p,v⟩ := descend_cost δ A H xs x
  have e := write_cost (replay o δ A t w q (R ∪ xs.toFinset)).value (descend δ A H xs x).value
  simp only [replay,j,write_value]
  refine ⟨trivial,?_⟩
  have a : xs.length*(160*(δ+1)) + 36*xs.length ≤ xs.length*(220*(δ+1)) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    nlinarith
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
