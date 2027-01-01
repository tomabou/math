import FastLDMI.TS2.Fetch.Cached

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}
variable {P : Script (Fin n) K} {i : Fin n} {v : Fin n × Fin n}
    {l : List (Dag.Label (Fin n) K)} {d : List (Key n)}

open TF
variable {V : Type} {U : List (Entry V K)} {E : Engine V K} {q : List V}
    {D F : List (List V)} {m b : ℕ}

variable [Fintype V] [DecidableEq V] {h : V → V} {B : Matrix V V K}
    {A : Site V K} {Y : List (Band (Fin n) V K)}
    {r : Fin n → V → K} {z : Fin n → Finset V}
    {G : Book V K l.length} {o : Order (Fin n)} {o' : AxesOrder}

def loadCost := steps [
      .read,.jump,.read,.jump,.read,.read,.write,.read,.jump,.read,
      .read,.jump,.read,.jump,.read,.read,.write,.write,.write]

inductive Weave (o : Order (Fin n)) (C : Dag.Board (Fin n) K)
    (T : List (Fin n × Fin n)) (U : List (Entry V K)) : Engine V K → ℕ → Prop
  | store {S j D t} :
    Prepare o C T S j → Gather U (recover (symbols C) T S).result D t →
    Weave o C T U (table U (issue T S).result D)
      (j+1+(issue T S).time+loadCost+(recover (symbols C) T S).time+t+emitCost D)

theorem Weave.same (y : Solid U) {E' : Engine V K} (a : Weave o C T U E m)
    (b : Weave o C T U E' c) : E = E' ∧ m = c := by
  cases a with
  | store p r =>
    cases b with
    | store q s =>
      obtain ⟨rfl,rfl⟩ := p.same q
      obtain ⟨rfl,rfl⟩ := r.unique y s
      exact ⟨rfl,rfl⟩

theorem retrieved (d : Axis V) (f : Plan h B A r z Y C T)
    (a : Prepare o C T S m) :
    List.Forall₂ (Correct (symbols C)) (issue T S).result (recover (symbols C) T S).result ∧
      nodes S ≤ 16*n + 12*T.length ∧
      ∃ G, TF.Complete h B A r z Y C T (issue T S).result G := by
  have e := f.grid.base f.ready f.slice f.active f.large
  have x := (a.valid e.1 e.2).1.size
  rw [Fintype.card_fin] at x
  refine ⟨?_,x,(f.built d (.issue a)).2⟩
  rw [(issue_spec ..).1]
  exact recover_valid e.1.upper _ _

theorem weave_total (d : Axis V) (o : Order (Fin n))
    (p : Pack h B c r z 0 U Y) (f : Plan h B A r z Y C T) :
    ∃ E m, Weave o C T U E m := by
  have e := f.grid.base f.ready f.slice f.active f.large
  obtain ⟨_,_,a⟩ := prepare_terminates e.1 o T
  obtain ⟨v,_,_,w⟩ := retrieved d f a
  obtain ⟨_,_,g⟩ := full p w v
  exact ⟨_,_,.store a g⟩

end Fetch

end
end FastLDMI.TS2
