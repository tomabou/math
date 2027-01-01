import FastLDMI.Wave.Tables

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


structure Input (I K : Type) where
  board : Board I K
  active : Finset I
  valid : Finset I
  owner : I → I
  free : Finset I
  kind : Bool

def prepare (o : Order I) (C : Board I K) (A : Finset I) (k : I)
    (s : State I) (x : Column I K) (y : Bool) : Pulse (Input I K) := do
  let h ← copy o k C.1 x.head
  let r ← copy o k C.2 x.row
  let b ← scan o x
  let a ← bits o k A b
  let l ← bits o k s.left true
  let u ← bits o k s.free y
  let f ← copy o k s.rep k
  let c ← Pulse.join h r
  let b ← Pulse.ref b
  let i ← Pulse.join a l
  let j ← Pulse.join f u
  Pulse.ref ⟨c,i.1,i.2,j.1,j.2,b⟩

theorem prepare_eq (o : Order I) (d : Dock C A p k) (w : Valid C A k s)
    (x : Column I K) (y : Bool) :
    (prepare o C A k s x y).val = ⟨put C k x,step k A (lit x),insert k s.left,
      plug k s.rep,step k s.free y,lit x⟩ := by
  simp only [prepare,Pulse.bind_val,Pulse.ref_val,Pulse.join,(copy_spec o k C.1 x.head).1,(copy_spec o k C.2 x.row).1,(copy_spec o k s.rep k).1,
    (scan_spec o x).1,step_spec o d.gap,step_spec o w.hidden,step_spec o w.zero.absent]
  rfl

theorem prepare_le (o : Order I) (C : Board I K) (A : Finset I) (k : I)
    (s : State I) (x : Column I K) (y : Bool) :
    (prepare o C A k s x y).time ≤ 250*(Fintype.card I+1) := by
  have := (copy_spec o k C.1 x.head).2
  have := (copy_spec o k C.2 x.row).2
  have := (scan_spec o x).2
  have := (bits_spec o k A (lit x)).2
  have := (bits_spec o k s.left true).2
  have := (bits_spec o k s.free y).2
  have := (copy_spec o k s.rep k).2
  simp only [prepare,Pulse.bind_time,Pulse.join,(scan_spec o x).1,Pulse.ref_time]
  omega


end
end FastLDMI.Wave
