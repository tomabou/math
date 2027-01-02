import NR15.Flag.PanelStack
import NR15.Flag.MergeIds

/-! Build the second target order using only prices at the first
stage. A common translation at later stages preserves this order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


def amountAt (x : Tray F) (t i : ℕ) := Roster.rate (stage x t).1.1 (arm x t i)
def keys (x : Tray F) := tab (0:ℤ) (rows x) (amountAt x 0)
def packet (x : Tray F) : Merge.Source := (x.1.1,keys x)
def prepare (x : Tray F) : Input F := (x,Merge.output (packet x))
def coherent (x : Tray F) :=
  ∀ t < len x, ∀ i < rows x, ∀ j < rows x,
    amountAt x 0 i ≤ amountAt x 0 j → amountAt x t i ≤ amountAt x t j

variable {x : Tray F}

theorem same (x : Tray F) : Same (prepare x) :=
  ⟨rfl,fun _ u => (Merge.inv (s:=packet x) u).1,fun _ u => Merge.align (s:=packet x) u⟩

theorem at_price (h : i < rows x) :
    arm (priced (prepare x) k) t i = arm x t (Merge.lookup (packet x) i) :=
  congrArg (stage x t).2.1 (Merge.at_sorted (s:=packet x) h)

theorem key_at (h : i < rows x) : keys x i = amountAt x 0 i := tab_in _ _ h

theorem prices (u : coherent x) (p : t < len x) :
    Lane.rising (stage x t).1 (rows x) (arm (priced (prepare x) k) t) := by
  intro i j v w
  rw [at_price (v.trans_lt w),at_price w]
  have b := (Merge.perm (keys x) (rows x)).inside i (v.trans_lt w)
  have a := (Merge.perm (keys x) (rows x)).inside j w
  have e := Merge.up (keys x) (rows x) i j (Nat.zero_le _) v w
  apply u t p _ b _ a
  rwa [key_at b,key_at a] at e

theorem paid_prepare {x : ι → Tray F} :
    Paid F x (prepare ∘ x) (fun i => Merge.price (rows (x i))) := by
  let T := fun i => Merge.price (rows (x i))
  have t : Budget T := fun _ => Merge.floor _
  have w := Paid.input (F:=F) (a:=x) (T:=T)
  have u : Paid F x (packet ∘ x) T :=
    w.fst.fst.pair ((show Fixed F (rows (F:=F)) by circuit).payTab (Fixed.int 0)
      (show Fixed F (fun y : Tray F × ℕ => amountAt y.1 0 y.2) by circuit)
      x t (fun _ => Merge.base _))
  exact w.pair (u.seq Merge.paid_output)

end NR15.Flag.Replay
