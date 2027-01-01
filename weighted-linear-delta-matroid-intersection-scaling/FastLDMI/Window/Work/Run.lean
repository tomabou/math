import FastLDMI.Window.Work.Collapse

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}

/-! # Iterating a restricted scan

Fuel is decremented only at genuine state transitions. On a stale entry
the list itself shortens. No transition ever rebuilds the price classes.
-/

namespace Agenda

def run [DecidableEq K] (Q : Agenda V) (e : Bank V K) (p : Keys V) :
    ℕ → Desk V K → List V → Result (Desk V K)
  | 0,d,_ => ⟨d,steps [.read,.jump,.read,.write]⟩
  | _+1,d,[] => ⟨d,steps [.read,.jump,.read,.jump,.read,.write]⟩
  | k+1,d,i::l =>
    let x := Q.task e p d i l
    let y := match x.value with
      | none => run Q e p (k+1) d l
      | some z => run Q e p k z.1 z.2
    ⟨y.value,x.cost+y.cost+steps [
        .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
        .jump,.read,.read,.read,.read,.read,.add,.read,.read,.read,.read,.jump,.read,.write]⟩
termination_by k _ l => (k,l.length)
decreasing_by all_goals simp_wf;all_goals omega

def close [DecidableEq K] (Q : Agenda V) (e : Bank V K) (p : Keys V) (d : Desk V K)
    (l : List V) :=
  let r := Q.run e p (3*Q.index.len+1) d l
  (⟨r.value,r.cost+steps [.read,.read,.read,.mul,.read,.add,.read,.read,.read,.read,
      .read,.read,.jump,.read,.write]⟩ : Result (Desk V K))

end Agenda

def Completed [DecidableEq K] (M : Model D) (q : V → ℤ) (c : ℤ) (p : Keys V)
    (P R : Finset V) (s : State V K) (l : List V) (A B κ : ℕ) (x : Result (Desk V K)) :=
    ∃ t, Evolve D s t ∧ Operating M q c p P R t x.value ∧ Pending D t P [] ∧
      Progress q s t A B ∧ x.cost ≤ unit κ * (l.length+1 + rate q s t A B)

omit [Fintype V] [DecidableEq V] [Field K] in
theorem bill_add {c z x y r : ℕ} (a : y ≤ x+r) (b : n ≤ unit κ * (y+1+z))
    (d : c+50 ≤ unit κ * (1+x+r-y)) :
    c+n+28 ≤ unit κ * (x+1+1+(r+z)) := by
  rw [show x+1+1+(r+z) = (1+x+r-y)+(y+1+z) by omega,mul_add]
  omega

end
end FastLDMI.Gliding
