import NR15.Flag.OrderedResponseGrid

/-! The pivot lane consumes one precomputed scalar per surviving
heavy arm. All scalars are read before any arm is overwritten. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Roster
open NR53 NR15.Run NR15.Root.Flag Numerical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {m n i j k : ℕ}


abbrev Press (F : Type) := Board F × ℤ × Mem F
abbrev Fired (F : Type) := Press F × Mem F

def eval (x : Press F) := Wires.evaluate (Wires.plain x.1.1.1.2.1).1 x.2.2
def row (x : Board F) (i : ℕ) := Wires.unit x.1.1.2.1 (x.1.1.1.2 i)
def rate (x : Board F) (i : ℕ) := Wires.rates x.1.1.2.1.1 (row x i)
def piece (x : Fired F) (i : ℕ) :=
  if rate x.1.1 i ≤ x.1.2.1 then update x.1.1 i x.1.2.2 x.2 else 0
def fire (x : Fired F) :=
  scatter x.1.1.1.1.1.1 id (piece x) (fun _ => 0)
def pivot (x : Press F) := fire (x,eval x)

theorem read {x : Press F} (v : i < x.1.1.1.1.1) :
    pivot x i = if rate x.1 i ≤ x.2.1 then update x.1 i x.2.2 (eval x) else 0 :=
  scatter_on (dest:=id) v fun _ _ h => by rw [show i = _ from h]; rfl

theorem pay_fire {a : ι → Fired F} (t : Budget T) (u : ∀ i, ((a i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => fire (a i)) T :=
  pay_scatter Fixed.var.fst.fst.fst.fst.fst.fst Fixed.var.snd
    (show Fixed F (fun z : Fired F × ℕ => piece z.1 z.2) by circuit)
    (show Fixed F (fun _ : Fired F => fun _ : ℕ => (0:F)) by circuit) t u

theorem pay_eval {a : ι → Press F} (t : Budget T)
    (w : ∀ i, ((Wires.plain (a i).1.1.1.2.1).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => eval (a i)) T := by
  let J := {z : Press F × ℝ // 1 ≤ z.2 ∧ ((Wires.plain z.1.1.1.1.2.1).1.1:ℝ) ≤ z.2}
  let r := fun i : ι => (⟨(a i,T i),t i,w i⟩ : J)
  let f := fun z : Press F => ((Wires.plain z.1.1.1.2.1).1,z.2.2)
  have b : Fixed F f := by unfold f; circuit
  have e := Wires.paid_evaluate (F:=F) (a:=fun i : J => f i.val.1) (T:=fun i => i.val.2)
    (fun j => j.property.1) (fun j => j.property.2)
  exact (b.paid a t).seq (e.pull r)

theorem pay_pivot {a : ι → Press F} (t : Budget T)
    (u : ∀ i, ((a i).1.1.1.1.1:ℝ) ≤ T i)
    (w : ∀ i, ((Wires.plain (a i).1.1.1.2.1).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => pivot (a i)) T :=
  (Paid.input.pair (pay_eval t w)).seq (pay_fire t u)

end NR15.Flag.Roster
