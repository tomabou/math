import NR15.Flag.ClusterPay
import NR15.Root.Honors
import NR53.PageBound

/-! Match the heavy-star wire log to its nonzero, nonexceptional
corrections. The ordinal scan includes both colors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Roster
open NR53 NR15.Run NR15.Root.Flag Numerical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {m n i j k : ℕ}


abbrev Sheet (F : Type) := Ids × Wires.Flagged F × Wires.Formula F
abbrev View (F : Type) := Sheet F × Ids
abbrev Board (F : Type) := View F × Cluster.Result F

def flagged (s : Sheet F) (i : ℕ) :=
  !(Wires.odd s.2.1 (s.1.2 i)) && !(decide (Wires.factor s.2.1 (s.1.2 i) = 0))
def live (s : Sheet F) := enumerate (flagged s) s.1.1
def view (s : Sheet F) : View F := (s,live s)
def name (v : View F) (i : ℕ) := v.1.1.2 (v.2.2 i)
def mult (v : View F) := scatter v.2.1 id (fun i =>
  Wires.factor v.1.2.1 (name v i)) (fun _ => 0)
def change (v : View F) := scatter v.2.1 id (fun i =>
  Wires.jump v.1.2.2 (name v i) (name v (i+1))) (fun _ => 0)
def data (v : View F) : Cluster.Input F :=
  ((v.2.1,change v),v.1.1.1,v.2.2,mult v)
def board (s : Sheet F) : Board F := (view s,Cluster.output (data (view s)))
def lead (x : Board F) (j : ℕ) := name x.1 (x.2.1.2 j)
def wire (x : Board F) (j : ℕ) := Wires.pointer x.1.1.2.1 (lead x j)

variable {s : Sheet F} {v : View F}

theorem flag : flagged s i = true ↔ Wires.active s.2.1 (s.1.2 i) := by
  simp [flagged,Wires.active]

theorem valid (g : i < (live s).1) :
    (live s).2 i < s.1.1 ∧ Wires.active s.2.1 (name (view s) i) :=
  ⟨((enumerate_spec _ _).valid _ g).1,flag.mp ((enumerate_spec _ _).valid _ g).2⟩

theorem increasing (a : i < j) (g : j < (live s).1) :
    (live s).2 i < (live s).2 j := Postorder.Split.Pages.enum_lt _ _ a g

theorem short (s : Sheet F) : (live s).1 ≤ s.1.1 := by
  have le (i : ℕ) (u : i < (live s).1) : i ≤ (live s).2 i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (ih (by omega)).trans_lt (increasing (Nat.lt_succ_self _) u)
  by_contra! g
  exact (valid g).1.not_ge (le _ g)

theorem every (h : k < s.1.1) (a : Wires.active s.2.1 (s.1.2 k)) :
    ∃ i < (live s).1, (live s).2 i = k :=
  (enumerate_spec _ _).all k h (flag.mpr a)

theorem at_mult (g : i < v.2.1) : mult v i = Wires.factor v.1.2.1 (name v i) :=
  scatter_on (dest:=id) g fun _ _ h => by rw [show i = _ from h]; rfl

theorem at_change (g : i < v.2.1) :
    change v i = Wires.jump v.1.2.2 (name v i) (name v (i+1)) :=
  scatter_on (dest:=id) g fun _ _ h => by rw [show i = _ from h]; rfl

end NR15.Flag.Roster
