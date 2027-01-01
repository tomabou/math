import FastLDMI.TS2.Flat.Select

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

abbrev Line (V K : Type) := Engine V K × List (List V)
variable {L : List (Line V K)} {x : Line V K} {T : List V}

def evaluator (E : Engine V K) : Scaling.Task (V → K) (List K) :=
  fun r L m => L = (E.eval r).result ∧ m = (E.eval r).time

theorem determined (E : Engine V K) : (evaluator E).Deterministic :=
  fun a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

def eval (E : Engine V K) (r : V → K) :=
  Pulse.call (evaluator E) (determined E) r []

theorem eval_eq (E : Engine V K) (r : V → K) :
    (eval E r).val = (E.eval r).result ∧ (eval E r).time = 1 + (E.eval r).time :=
  Pulse.call_run (p:=evaluator E) (x:=r) (determined E) [] (show evaluator E r (E.eval r).result
    (E.eval r).time from ⟨rfl,rfl⟩)

def find (r : V → K) (x : Line V K) := do
  let E ← Pulse.fst x
  let Z ← Pulse.snd x
  let q ← eval E r
  select q Z

def prefer (q : Option (List V)) (y : List V) :=
  Pulse.cases q (fun _ => ref y) ref

def ask (L : List (Line V K)) (r : V → K) := roll L (find r) [] prefer

theorem ask_cons (x : Line V K) (L : List (Line V K)) (r : V → K) :
    (ask (x::L) r).val = (find r x).val.getD (ask L r).val := by
  change (prefer (find r x).val (ask L r).val).val = _
  cases (find r x).val <;> rfl

theorem ask_step (x : Line V K) (L : List (Line V K)) (r : V → K) :
    (ask (x::L) r).time = 4 + (find r x).time + 1 + (ask L r).time + 1 + 4 := by
  have e (q : Option (List V)) (y : List V) : (prefer q y).time = 4 := by
    cases q <;> rfl
  rw [ask,roll]
  simp only [e]
  rfl

theorem find_one (a : F.Rule h B X) (g : TF.Good E F l) (r : V → K)
    (H : Fin n → List V) :
    let o := (find r (E,List.ofFn H)).val
    (o = none ∧ X.off r) ∨ ∃ i, o = some (H i) ∧ F.starts r i := by
  simp only [find,bind_val,Pulse.fst,Pulse.snd,(eval_eq E r).1,g.run]
  rcases selected (fun i => r ⬝ᵥ F.arm i) H with ⟨p,b⟩|y
  · exact .inl ⟨p,(a.iff r).mp b⟩
  exact .inr y

theorem find_time (g : TF.Good E F l) (r : V → K) (R : List (List V)) :
    (find r (E,R)).time ≤ (l+30)*(n+1) := by
  have b := select_time (E.eval r).result R
  rw [g.run,List.length_ofFn] at b
  simp only [find,bind_time,Pulse.fst,Pulse.snd,(eval_eq E r).2,(eval_eq E r).1,g.run]
  nlinarith [g.time r]

end Flat

end
end FastLDMI.TS2
