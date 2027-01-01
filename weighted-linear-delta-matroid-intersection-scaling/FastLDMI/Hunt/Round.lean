import FastLDMI.Hunt.Resolve
import FastLDMI.Pulse.Iterate

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

abbrev Work (V K : Type) := State V K × List V
abbrev Result (V K : Type) := State V K ⊕ Work V K

def again (t : State V K) (l : List V) : Pulse (Result V K) := do
  let y ← Pulse.join t l
  ref (.inr y)

def restart (d : Axis V) (m : V → V) (p : List V) (t : State V K) : Pulse (Result V K) := do
  let b ← awaken t p
  Pulse.cases b (fun _ => ref (.inl t)) fun i => do
    let u ← wake d m p t i
    again u p

def handle (d : Axis V) (o : V → V → Pulse K) (f : V → K)
    (p : List V) (t : State V K) (i : V) (l z : List V) : Pulse (Result V K) := do
  let b ← find d o f t i z
  Pulse.cases b (fun _ => do
    let u ← save o f t i z
    again u l) fun a => do
    let u ← resolve d p t i a
    again u p

def step (d : Axis V) (m : V → V) (o : V → V → Pulse K) (f : V → K)
    (h : V) (p b : List V) (t : State V K) (i : V) (l : List V) := do
  let x ← waits d m t i
  test x (fun _ => do
    let j ← read m i
    let y ← equal d j h
    let z ← test y (fun _ => ref b) (fun _ => ref p)
    handle d o f p t i l z) (fun _ => again t l)

def run (d : Axis V) (m : V → V) (o : V → V → Pulse K) (f : V → K)
    (h : V) (p b : List V) (x : Work V K) := do
  let t ← Pulse.fst x
  let l ← Pulse.snd x
  inspect l (fun _ => restart d m p t) (step d m o f h p b t)

variable {p b z : List V}
theorem run_nil (d : Axis V) (D : Data V K) (o : V → V → Pulse K)
    (h : V) (p b : List V) (t : State V K) :
    (run d D.hub o D.c h p b (t,[])).val = (restart d D.hub p t).val ∧
    (run d D.hub o D.c h p b (t,[])).time = 8+(restart d D.hub p t).time :=
  ⟨rfl,by simp only [run,bind_time,Pulse.fst,Pulse.snd,inspect]; omega⟩

theorem run_skip (d : Axis V) (o : V → V → Pulse K) (h : V) (p b l : List V)
    (x : ¬t.waits D i) :
    (run d D.hub o D.c h p b (t,i::l)).val = .inr (t,l) ∧
    (run d D.hub o D.c h p b (t,i::l)).time ≤ 128 := by
  have e := mt (waits_val d D t i).mp x
  simp only [run,bind_time,bind_val,Pulse.fst,Pulse.snd,inspect,step,test_val,test_time,
    if_neg e,again,Pulse.join,ref_val,ref_time,true_and]
  have := waits_le d D.hub t i; omega

theorem run_do (d : Axis V) (o : V → V → Pulse K) (h : V) (p b l : List V)
    (x : t.waits D i) :
    let z := if D.hub i = h then b else p
    (run d D.hub o D.c h p b (t,i::l)).val = (handle d o D.c p t i l z).val ∧
    (run d D.hub o D.c h p b (t,i::l)).time ≤ 128+(handle d o D.c p t i l z).time := by
  have e := (waits_val d D t i).mpr x
  simp only [run,bind_time,bind_val,Pulse.fst,Pulse.snd,inspect,step,test_val,test_time,
    if_pos e,Pulse.read,equal,ref_val,ref_time,ite_self,decide_eq_true_eq,true_and]
  have := waits_le d D.hub t i; omega

theorem restart_done (d : Axis V) (m : V → V) (e : (awaken t p).val = none) :
    (restart d m p t).val = .inl t ∧ (restart d m p t).time ≤ 50*(p.length+1) := by
  simp only [restart,bind_time,bind_val,e,Pulse.cases,ref_val,ref_time,true_and]
  have := awaken_le t p; omega

theorem restart_wake (d : Axis V) (m : V → V) (e : (awaken t p).val = some i) :
    (restart d m p t).val = .inr ((wake d m p t i).val,p) ∧
    (restart d m p t).time ≤ 120*(p.length+1) := by
  simp only [restart,bind_time,bind_val,e,Pulse.cases,again,Pulse.join,ref_time,ref_val,true_and]
  have := awaken_le t p; have := wake_le d m p t i; omega


end
end FastLDMI.Hunt.Code
