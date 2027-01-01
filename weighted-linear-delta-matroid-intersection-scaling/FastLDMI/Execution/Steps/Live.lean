import FastLDMI.Execution.Steps.Scan
import FastLDMI.Spoke.Budget

/-!
# Reading the current version of the first-contact ledger

The per-address code reads the flag and the recorded parent at that
address. For the corrected column it also needs the parent at the
group tag. This file isolates those three dependencies, including
the control path taken by the contact calculation.
-/

open LDMI
namespace FastLDMI.Steps
open Scan Scan.State Spoke

variable {A B V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {n : ℕ} {f g : A → B} {d : Axis V}

theorem scan_cast (p : Scan.Machine.Code d K n f) (h : ∀ x, f x = g x) (x : A) :
    (p.asFunction h).time x = p.time x := by
  have e := funext h
  subst g
  rfl

namespace ActiveRow

variable [Fintype V] {D : Data V K} {s : State V K} {i j : V} {a : Ledger V}

def readAt (s : State V K) (a : Ledger V) : State V K :=
  { s with seen := a.1, first := a.2 }

omit [DecidableEq K] in
theorem columns (hp : a.2 (s.tag i) = s.first (s.tag i)) :
    (readAt s a).trial D i = s.trial D i := by
  simp only [trial,ratio,parent,readAt,hp]
  rfl

theorem next (hp : a.2 (s.tag i) = s.first (s.tag i))
    (hz : a.1 j = s.seen j) (hf : a.2 j = s.first j) :
    let u := (readAt s a).commit D i
    let v := s.commit D i
    (u.seen j,u.first j) = (v.seen j,v.first j) := by
  simp only [commit,columns hp]
  simp only [readAt,hz,hf]


end ActiveRow
end FastLDMI.Steps
