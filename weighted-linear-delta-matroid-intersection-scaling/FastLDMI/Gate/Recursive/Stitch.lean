import FastLDMI.Gate.Recursive.Reach
import FastLDMI.TS2.Stitch.Oracle

/-! # The TS2 weighted call, from actual operands to the continuation -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 4700
set_option maxHeartbeats 620000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

open Envelope
variable {N : ℕ} {x : Concrete.Hardware}

open TS2.Recursive (Legal seed front back compile PairTable Labels)
open TS2.Stitch (Close)

variable {A : PairTable i K} {w : Fin i → ℕ}

theorem input (a : Legal A) (b : ∀ l, w l ≤ N) : InputOK N (seed A,w) :=
  ⟨a.alternating,TS2.Recursive.isolated A,a.only,b⟩

/-- One sequence step is charged after each of the two subcalls. -/
def charge (A : PairTable i K) (w : Fin i → ℕ) (y : TS2.Recursive.Log i K) (t : ℕ) :=
  (front (A,w)).time + t + 1 + (back y).time + 1

theorem compiled {r : TS2.Recursive.Logger i K} (e : r (seed A,w) y t) :
    compile r (A,w) (back y).val (charge A w y t) := by
  obtain ⟨_,⟨z,_⟩,_⟩ := TS2.Recursive.front_le A w
  exact ⟨y,_,_,⟨_,_,_,⟨z,rfl⟩,e,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem call {r : TS2.Recursive.Logger i K} (d : Scaling.Task.Deterministic (compile r))
    (e : r (seed A,w) y t) (finish : Close i K) (α : Labels i → K) :
    let u := TS2.Stitch.query (compile r) d finish A α w
    let v := finish α (back y).val
    u.val = v.val ∧ u.time = 5 + (1 + charge A w y t + 1 + v.time) := by
  obtain ⟨z,p⟩ := Pulse.call_run (p:=compile r) (x:=(A,w)) d
    (TS2.Stitch.empty K i) (compiled e)
  simp only [TS2.Stitch.query,Pulse.bind_val,Pulse.bind_time,Pulse.join,z,p,true_and]

/-- The precise hypothesis on a weighted caller source used in TS2.Stitch.
The clock includes front and back, two sequence steps, the dispatch and
both binds in the query. The continuation receives the paid back result. -/
theorem stitch (v : x.Valid) {hstar h c : ℕ}
    (law : (Roster.lowerSource v K N).Legal N hstar h c) (small : i ≤ 12*hstar)
    (a : Legal A) (b : ∀ l, w l ≤ N) (finish : Close i K) (α : Labels i → K) :
    let src := Roster.lowerSource v K N
    let u := TS2.Stitch.query (compile (src.solver i))
      (TS2.Stitch.deterministic src i) finish A α w
    size i < N ∧ ∃ y t, src.solver i (seed A,w) y t ∧
      u.val = (finish α (back y).val).val ∧
      u.time = 5 + (1 + charge A w y t + 1 + (finish α (back y).val).time) ∧
      (∃ f, Checked v N (seed A,w) y t f) ∧
      ∀ f, steps (originalBank (setup v K i)) (seed A,w) f →
        Checked v N (seed A,w) y t f := by
  obtain ⟨y,⟨t,e,_⟩,_⟩ := (law i small).run a.alternating
    (TS2.Recursive.isolated A) a.only w b
  obtain ⟨z,d,g⟩ := invocation v (N:=N) (fun j _ => Concrete.build v K j) (input a b) e
  obtain ⟨j,k⟩ := call (r:=(Roster.lowerSource v K N).solver i)
    (TS2.Stitch.deterministic _ _) e finish α
  exact ⟨z,y,t,e,j,k,d,g⟩

end
end FastLDMI.Gate.Recursive
