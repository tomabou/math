import FastLDMI.Spoke.Earliest

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Scan.Machine Scan.Machine.Code Tick
variable [DecidableEq K]

def factor (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K 500 (fun x : Ask V K => x.1.2.ratio x.1.1 x.2) := by
  let p := (left d K (Data V K) (State V K)).first V
  let q := (right d K (Data V K) (State V K)).first V
  refine cap (Code.ratio p q (right d K (Context V K) V)) ?_
  norm_num [Atom.time]

def fresh (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K 1000 (fun x : Ask V K × V =>
      let u := x.1.1.2.commit x.1.1.1 x.1.2
      (u.seen x.2,u.first x.2)) := by
  let p := ((left d K (Data V K) (State V K)).first V).first V
  let q := ((right d K (Data V K) (State V K)).first V).first V
  let i := (right d K (Context V K) V).first V
  let j := right d K (Ask V K) V
  let a := (trialCell p q i j).nz
  let old := q.seen j
  refine asFunction (cap ((old.disj a).pair (branch (old.disj a.negate)
    ((q.use .parents).atIdx j) (i.use .yes))) ?_) ?_
  · norm_num [Atom.time]
  intro x;simp [State.commit]

abbrev Ledger (V : Type) := (V → Bool) × (V → Option V)

def mark (d : Axis V) (D : Data V K) (s : State V K) (i : V)
    (x : Ledger V) (j : V) : Tick (Ledger V) := do
  let u ← run (fresh d K) (((D,s),i),j)
  let a ← pulse (Pulse.put x.1 j u.1)
  let b ← pulse (Pulse.put x.2 j u.2)
  Tick.pair a b

theorem mark_le (d : Axis V) (x : Ledger V) (i j : V) :
    (mark d D s i x j).time ≤ 1100 := by
  simp only [mark,bind_time,Tick.pair,pulse,Pulse.join,Pulse.put]
  have := run_le (fresh d K) (((D,s),i),j)
  omega

def putAll (d : Axis V) (D : Data V K) (s : State V K) (i : V) (l : List V) :=
  each (mark d D s i) (s.seen,s.first) l

theorem news (d : Axis V) (l : List V) (x : Ledger V) (j : V) :
    let b := (each (mark d D s i) x l).val
    (b.1 j,b.2 j) = if j ∈ l then ((s.commit D i).seen j,(s.commit D i).first j)
      else (x.1 j,x.2 j) := by
  induction l generalizing x with
  | nil => simp [each]
  | cons k l ih =>
    simp only [each]
    rw [ih]
    by_cases p : j = k
    · subst k
      simp [mark,bind_val,run_val,Tick.pair,pulse,Pulse.join,Pulse.put]
    simp [mark,bind_val,run_val,Tick.pair,pulse,Pulse.join,Pulse.put,p]

theorem putAll_eq (d : Axis V) (z : ∀ j, j ∉ l →
    (s.commit D i).seen j = s.seen j ∧ (s.commit D i).first j = s.first j) :
    (putAll d D s i l).val = ((s.commit D i).seen,(s.commit D i).first) := by
  have h (j) : ((putAll d D s i l).val.1 j,(putAll d D s i l).val.2 j) =
      ((s.commit D i).seen j,(s.commit D i).first j) := by
    rw [putAll,news];split
    · rfl
    rename_i g
    rw [(z _ g).1,(z _ g).2]
  exact Prod.ext (funext fun j => (Prod.mk.inj (h j)).1) (funext fun j => (Prod.mk.inj (h j)).2)


end
end FastLDMI.Spoke
