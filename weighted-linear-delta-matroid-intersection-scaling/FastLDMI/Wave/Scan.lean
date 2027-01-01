import FastLDMI.Wave.Report
import FastLDMI.Pulse.Sum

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


def lit (x : Column I K) := decide (x.head ≠ 0 ∨ ∃ i, x.row i ≠ 0)

def scan (o : Order I) (x : Column I K) : Pulse Bool := do
  let a ← Pulse.fzero (← Pulse.ref x.head)
  let n ← Pulse.countOn o.axis univ fun i => do
    let v ← Pulse.read x.row i
    let z ← Pulse.fzero v
    Pulse.xor z true
  Pulse.test a (fun _ => Pulse.lt 0 n) (fun _ => Pulse.ref true)

theorem scan_spec (o : Order I) (x : Column I K) :
    (scan o x).val = lit x ∧ (scan o x).time ≤ 50 * (Fintype.card I + 1) := by
  constructor
  · cases h : x with
    | mk w d =>
      apply Bool.eq_iff_iff.mpr
      simp only [scan,Pulse.bind_val,Pulse.test_val,Pulse.countOn_val,lit,
        Pulse.read,Pulse.fzero,Pulse.xor,Pulse.ref_val,Pulse.lt,decide_eq_true_eq]
      by_cases g : w = 0
      · simp [g,card_pos,Finset.Nonempty]
      simp [g]
  let f (i : I) : Pulse Bool := do
    let v ← Pulse.read x.row i
    let z ← Pulse.fzero v
    Pulse.xor z true
  have h := Pulse.countOn_le (n := 12) o.axis univ (f := f) (fun _ => by
    simp only [f,Pulse.read,Pulse.bind_time,Pulse.fzero,Pulse.xor];decide)
  rw [Axis.length_eq] at h
  unfold f Pulse.fzero at h
  simp only [scan,Pulse.bind_time,Pulse.ref_time,Pulse.test_time,Pulse.lt,Pulse.fzero]
  split <;> omega

def stock (o : Order I) (A L : Finset I) (φ : I → I) : Pulse ℕ :=
  Pulse.countOn o.axis univ fun i => do
    let a ← Pulse.bit A i
    Pulse.test a (fun _ => do
      let j ← Pulse.read φ i
      Pulse.equal o.axis j i) (fun _ => Pulse.bit L i)

theorem stock_spec (o : Order I) (A L : Finset I) (φ : I → I) :
    (stock o A L φ).val = (live A L φ).card ∧
      (stock o A L φ).time ≤ 50 * (Fintype.card I+1) := by
  refine ⟨?_,?_⟩
  · rw [stock,Pulse.countOn_val]
    congr 1;ext i
    by_cases n : i ∈ A <;>
      simp [Pulse.test_val,Pulse.bit,Pulse.equal,Pulse.read,n,live]
  apply (Pulse.countOn_le (n := 25) _ _ ?_).trans
  · rw [Axis.length_eq];omega
  intro i
  simp only [Pulse.bind_time,Pulse.bit,Pulse.test_time,Pulse.read,Pulse.equal]
  split <;> decide


end
end FastLDMI.Wave
