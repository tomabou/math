import FastLDMI.Wave.Tag

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar


def hand (o : Order I) (p k : I) (d : Input I K)
    (J : Finset I) (ψ : I → I) (P : Script I K) :=
  Cull.Pay.hand o d.board d.active d.valid d.owner J ψ d.free (p,k) P

def store (o : Order I) (A : Finset I) (p k : I) (s : State I) (d : Input I K)
    (J : Finset I) (ψ : I → I) (P : Script I K) :=
  finish o d.board A p k s d.kind J ψ (P.emit (p,k) [] []).result
    (hand o p k d J ψ P).result

def enter := steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.read,.read,.read,.jump,.write,.write,.jump]

inductive Act (o : Order I) (A : Finset I) (p k : I) (s : State I) (d : Input I K) :
    Note I K → State I → ℕ → Prop
  | done {J ψ P n} : d.active ⊆ d.valid →
      ExecProbe o (symbols d.board) d.active d.valid d.owner p k J ψ P n →
      Act o A p k s d (store o A p k s d J ψ P).val.1 (store o A p k s d J ψ P).val.2
        (enter + n + (P.emit (p,k) [] []).time + (hand o p k d J ψ P).time +
          (store o A p k s d J ψ P).time)

def Run (o : Order I) (C : Board I K) (A : Finset I) (p k : I) (s : State I)
    (x : Column I K) (y : Bool) (r : Note I K) (z : State I) (n : ℕ) :=
  ∃ t, Act o A p k s (prepare o C A k s x y).val r z t ∧
    n = (prepare o C A k s x y).time + 1 + t

variable {r r' : Note I K} {z' : State I} {n' : ℕ}

theorem Run.same (e : Run o C A p k s x y r z n) (f : Run o C A p k s x y r' z' n') :
    r = r' ∧ z = z' ∧ n = n' := by
  obtain ⟨_,u,rfl⟩ := e
  obtain ⟨_,v,rfl⟩ := f
  cases u with
  | done m u =>
    cases v with
    | done _ v =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := u.identical v m
      exact ⟨rfl,rfl,rfl⟩

inductive Stamp (C : Board I K) (A : Finset I) (p k : I) (s : State I)
    (x : Column I K) (y : Bool) : Note I K → State I → ℕ → Prop
  | made {J ψ P v} : Turn C A p k s x (lit x) y J ψ P v →
      Stamp C A p k s x y (tag (put C k x) A p k s (lit x) J ψ P v)
        (result k J ψ v) P.size


end
end FastLDMI.Wave
