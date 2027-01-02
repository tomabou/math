import NR15.Root.CastParts
import NR15.Run.Stack

/-! Linear-time postorder of a sparse graph, with repeated edges allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR15.Run Finset
namespace Topology
open Flow
variable {F : Type} [Field F] [DecidableEq F] {n m i j k : ℕ}

abbrev Frame := ℕ × ℕ
abbrev Trail := Flow.Stack Frame
abbrev Output := Mem Bool × Flow.Stack ℕ
abbrev Graph := Mem (Flow.Stack ℕ)
abbrev State := Trail × Output

def event (g : Graph) (i a : ℕ) := (g i).2 a
def full (g : Graph) (i : ℕ) := (i,(g i).1)
def trail := Flow.Stack.repr (0,0)
def finish (i : ℕ) (d : Output) : Output := (store d.1 i true,Flow.Stack.put i d.2)

open Flow.Stack
def advance (g : Graph) (z : State) : State :=
  let u := front z.1
  let t := pop (0,0) z.1
  if ready z.1 then z
  else if u.2 = 0 then (t,finish u.1 z.2)
  else
    let j := event g u.1 (u.2-1)
    let t' := put (u.1,u.2-1) t
    (if z.2.1 j then t' else put (full g j) t',z.2)

def Packed (p : List Frame) (d : Output) : State := (trail p,d)
def run (g : Graph) (n : ℕ) (z : State) := NR53.scan z (fun _ => advance g) n

variable {d u v : Output} {g : Graph} {p q r : List Frame}

theorem fixed_advance : Fixed F (fun x : Graph × State => advance x.1 x.2) := by
  unfold advance
  circuit

theorem none (g : Graph) (d : Output) (n : ℕ) :
    run g n (Packed [] d) = Packed [] d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance g (run g n (Packed [] d)) = _
    rw [ih]
    rfl

theorem end_at (g : Graph) (i : ℕ) (p : List Frame) (d : Output) :
    advance g (Packed ((i,0)::p) d) = Packed p (finish i d) := by
  simp [advance,Packed,trail,Flow.Stack.repr]

theorem continue_at (g : Graph) (i n : ℕ) (p : List Frame) (d : Output) :
    advance g (Packed ((i,n+1)::p) d) =
      Packed (if d.1 (event g i n) then (i,n)::p else full g (event g i n)::(i,n)::p) d := by
  by_cases t : d.1 (event g i n) <;> simp [advance,Packed,trail,Flow.Stack.repr,t]

theorem run_add (g : Graph) (z : State) (n m : ℕ) :
    run g (n+m) z = run g m (run g n z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (advance g) ih

def load (g : Graph) (S : Finset ℕ) :=
  ∑ i ∈ S, ((g i).1+1)
def Follows (g : Graph) (r : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ i ∈ S, ∀ k < (g i).1, event g i k ∈ S ∧ r (event g i k) < r i

def Log (g : Graph) (S : Finset ℕ) (l : List ℕ) (d : Output) :=
  d.2 = Flow.Stack.repr 0 l ∧ l.toFinset ⊆ S ∧ l.Nodup ∧ (∀ i, d.1 i ↔ i ∈ l) ∧
    ∀ i ∈ l, ∀ k < (g i).1, ∃ a b, l = a ++ i :: b ∧ event g i k ∈ b

def seed : Output := (fun _ => false,empty 0)

theorem initial (g : Graph) (S : Finset ℕ) : Log g S [] seed := by simp [Log,seed,Flow.Stack.repr]

end Topology
end NR15.Root.Flag
