import NR15.Flag.ScriptPaid

/-! The full ordinary order is inherited from the heavy ledger.
The one-color list is obtained by the same stable selection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Issue
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type} {T : ι → ℝ}

abbrev Input (F : Type) := Roster.Board F × Bool × ℕ
def head (x : Input F) := x.1.1.1.1
def sheet (x : Input F) := x.1.1.1.2.1
def named (x : Input F) (i : ℕ) := (head x).2 i
def out (x : Input F) (i : ℕ) := Wires.unit (sheet x) (named x i)
def used (x : Input F) (i : ℕ) :=
  !Wires.odd (sheet x) (named x i) && (!x.2.1 || Wires.palette (sheet x).1 (out x i))
def ord (x : Input F) := enumerate (used x) (head x).1
abbrev View (F : Type) := Input F × Ids
def view (x : Input F) : View F := (x,ord x)
def dst (y : View F) (i : ℕ) := named y.1 (y.2.2 i)
def names (y : View F) := (y.2.1,tab 0 y.2.1 (dst y))
def flags (y : View F) := scatter y.2.1 (dst y) (fun _ => true) (fun _ => false)
def ops (y : View F) := scatter y.2.1 (dst y)
  (fun i => Roster.op y.1.1 y.1.2.1 (y.2.2 i)) (fun _ => (0,0))
def fresh (x : Input F) := tab 0 (Wires.len (sheet x).1) (fun i => x.2.2+i)
def after (y : View F) := scatter y.2.1 (out y.1 ∘ y.2.2) (dst y) (fresh y.1)
def stage (x : Input F) : Script.Act F :=
  ((names (view x), flags (view x)), ops (view x), Roster.fork (sheet x) x.2.1 (fresh x))

variable {x : Input F}

theorem valid (h : i < (ord x).1) :
    (ord x).2 i < (head x).1 ∧ used x ((ord x).2 i) :=
  (enumerate_spec _ _).valid _ h

theorem hit (u : i < (head x).1) (v : used x i) : ∃ j < (ord x).1, (ord x).2 j = i :=
  (enumerate_spec _ _).all _ u v

theorem sorted (d : i < j) (u : j < (ord x).1) : (ord x).2 i < (ord x).2 j :=
  Postorder.Split.Pages.enum_lt _ _ d u

theorem short (x : Input F) : (ord x).1 ≤ (head x).1 := by
  have le (i : ℕ) (u : i < (ord x).1) : i ≤ (ord x).2 i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (ih (by omega)).trans_lt (sorted (Nat.lt_succ_self _) u)
  by_contra! g
  exact (valid g).1.not_ge (le _ g)

end NR15.Flag.Issue
