import FastLDMI.Spoke.Stamp
import FastLDMI.Spoke.Events

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Tick
variable [DecidableEq K]

def book (d : Axis V) (r : List V) (D : Data V K) (s : State V K)
    (i : V) (c : K) (b : Bool) : Tick (State V K × Bool) := do
  let z ← pulse (Pulse.fzero c)
  flag b
    (fun _ => do
      let t ← save d D s i c r
      pair t true)
    (fun _ => flag z (fun _ => do
      let t ← save d D s i c r
      pair t false) (fun _ => do
      let t ← save d D s i c d.indices
      pair t true))

def confirm (d : Axis V) (r : List V) (D : Data V K) (s : State V K)
    (i : V) (b : Bool) : Tick (State V K × Bool) := do
  let c ← run (factor d K) ((D,s),i)
  book d r D s i c b

def paidNow (D : Data V K) (s : State V K) (i : V) (b : Bool) :=
  b || decide (s.ratio D i ≠ 0)

def credit (d : Axis V) (b : Bool) := if b then 0 else 1200 * (d.len+1)

variable {b : Bool}

theorem confirm_eq (d : Axis V) (e : Fan D H) (m : i ∈ H) (y : Paid D H s b)
    (u : ∀ j, j ∉ H → j ∈ r) :
    (confirm d r D s i b).val = (s.commit D i,paidNow D s i b) := by
  have k (x : b = true ∨ s.ratio D i = 0) := save_eq (D := D) (s := s) (i := i) (l := r) d
    (fun j n => y.skip e m x (not_not.mp fun z => n (u _ z)))
  have f := save_eq (D := D) (s := s) (i := i) (l := d.indices) d
    (fun j n => (n (d.contains j)).elim)
  simp only [confirm,bind_val,run_val,book,flag_val,pulse,Pulse.fzero,decide_eq_true_eq,
    pair,Pulse.join,paidNow]
  cases b
  · by_cases p : s.ratio D i = 0
    · simp only [Bool.false_eq_true,if_false,if_pos p,bind_val,k (.inr p)]
      simp [p]
    simp [p,f]
  simp [k (.inl rfl)]

theorem confirm_time (d : Axis V) :
    (confirm d r D s i b).time + credit d (paidNow D s i b)
    ≤ 2000*(r.length+1)+credit d b := by
  have z := run_le (factor d K) ((D,s),i)
  have e := save_le (l := r) (D := D) (s := s) (i := i) d (s.ratio D i)
  have f := save_le (l := d.indices) (D := D) (s := s) (i := i) d (s.ratio D i)
  rw [← Axis.len] at f
  cases b <;> simp only [confirm,bind_time,bind_val,run_val,book,flag_time,pulse,
    Pulse.fzero,pair,Pulse.join,credit,paidNow,decide_eq_true_eq,Bool.true_or,
    Bool.false_or,if_true,Bool.false_eq_true,if_false] <;> (try split_ifs) <;> omega


end
end FastLDMI.Spoke
