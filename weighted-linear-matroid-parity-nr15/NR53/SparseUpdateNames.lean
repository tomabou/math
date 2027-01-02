import NR53.AlarmRead
import NR53.RecordWireData
import NR53.UncutFlags

/-! Each reported address supplies at most two physical names. A virtual source is harmless even if its number coincides with a real column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.SparseUpdate
open Held.Online Held.Online.Sweep Held.Online.Flex Front.Pulse.Journal
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t w l : ℕ} {b o : Bool} {z y : Held.Frame F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Mem F} {d : Alarm.Record}

def code (d : Alarm.Record) (k : ℕ) :=
  if k < d.1 then Alarm.col (d.2 k)+1 else Alarm.row (d.2 (k-d.1))+1

def Listed (n : ℕ) (d : Alarm.Record) (a : Mem F) : Prop :=
  ∀ j < n, (∀ l < d.1+d.1, code d l ≠ j+1) → a j = 0

theorem listed (v : Front.Drive F) (speed : Mem (Bool × ℤ)) (d : Alarm.Record) (n : ℕ) :
    Listed n d (outcome v speed d).2 := by
  intro j _ e
  apply omitted
  rintro ⟨l,h,x⟩
  have c := e l (by omega)
  have y := e (d.1+l) (by omega)
  rw [code,ite_eq_left h] at c
  rw [code,ite_eq_right (by omega),Nat.add_sub_cancel_left] at y
  rcases x with w|w
  · exact c (by rw [w])
  unfold mateIndex at w
  split at w
  · exact y (by rw [w])
  exact c (by rw [w])

theorem fixed_code {d : X → Alarm.Record} {k : X → ℕ} (u : Fixed F d) (v : Fixed F k) :
    Fixed F (fun x => code (d x) (k x)) :=
  Fixed.by_test (v.lt u.fst) ((Alarm.fixed_col (u.snd.get v)).inc (.num 1))
    ((Alarm.fixed_row (u.snd.get (v.dec u.fst))).inc (.num 1))

end NR53.Phys.Uncut.SparseUpdate
