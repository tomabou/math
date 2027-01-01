import FastLDMI.Gate.View.Roll
import FastLDMI.Global.Concrete.Form

/-! # The exact domain, operand and clock of an issue

Seven scalar operations construct the operand. There are two indexed
reads, a local reference and four pair constructors. Including the
seven sequence links and the dispatch, they cost 31 steps.
-/
namespace FastLDMI.Gate.View
open Scaling
noncomputable section

namespace Flow
variable {A B : Type}

def shift (n : ℕ) (r : B → ℕ → Prop) : B → ℕ → Prop :=
  fun v t => ∃ j, r v j ∧ t = n+j

theorem shift_shift (n m : ℕ) (r : B → ℕ → Prop) :
    shift n (shift m r) = shift (n+m) r := by
  funext v t
  apply propext
  constructor
  · rintro ⟨_,⟨j,q,rfl⟩,rfl⟩
    exact ⟨j,q,(Nat.add_assoc ..).symm⟩
  · rintro ⟨j,q,rfl⟩
    exact ⟨m+j,⟨j,q,rfl⟩,Nat.add_assoc ..⟩

theorem run_atom (p : Pulse A) (k : A → Flow B) :
    (atom p >>= k).run = shift (p.time+1) (k p.val).run := by
  funext v t
  apply propext
  constructor
  · rintro ⟨x,i,j,⟨rfl,rfl⟩,r,e⟩
    exact ⟨j,r,e⟩
  · rintro ⟨j,r,e⟩
    exact ⟨_,_,j,⟨rfl,rfl⟩,r,e⟩

theorem run_query (p : Task A B) (d : p.Deterministic) (x : A) (fallback : B) :
    (query p d x fallback).run = shift 1 (p x) := rfl

end Flow

open Global Global.Finder Arbor Platter
open Platter.Concrete (Settings)
open Flow (atom)
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3700
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

def issue (d : Settings V K) (mate : V → V) (X : Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) : Flow (Record (Fin b) K) := do
  let i ← atom (Pulse.read idx h)
  let x ← atom (Pulse.ref X.nodes)
  let v ← atom (Pulse.read x h)
  let l ← atom (Pulse.join v e)
  let j ← atom (Pulse.join i l)
  let l' ← atom (Pulse.join h j)
  let j' ← atom (Pulse.join mate l')
  Flow.query (d.desk.process b) (d.desk.det b) j' ⟨∅,fun _ => 0,0,fun _ => ∅⟩

theorem issue_clock (d : Settings V K) (mate : V → V) (X : Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) :
    (issue d mate X e idx h).run =
      Flow.shift 31 (d.desk.process b (mate,h,idx h,X.nodes h,e)) := by
  simp only [issue,Flow.run_atom,Flow.shift_shift]
  exact Flow.shift_shift 30 1 (d.desk.process b (mate,h,idx h,X.nodes h,e))

theorem issue_old (d : Settings V K) (mate : V → V) (X : Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) :
    (issue d mate X e idx h).old = Platter.Concrete.issue d mate X e idx h := rfl

theorem issue_exact (d : Settings V K) (mate : V → V) (X : Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) {u k}
    (r : d.desk.process b (mate,h,idx h,X.nodes h,e) u k) :
    let q := Platter.Concrete.issue d mate X e idx h
    q.val = u ∧ q.time = 31+k := by
  apply (issue d mate X e idx h).agrees
  rw [issue_clock]
  exact ⟨k,r,rfl⟩

end
end FastLDMI.Gate.View
