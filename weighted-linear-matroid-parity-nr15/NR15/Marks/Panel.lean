import NR15.Marks.Truth
import NR53.SumCode
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marks

open NR53 NR53.Branched NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Repair.Actual.Middle.Veil
open NR15.Flag NR15.Flag.Tail NR15.Root.Solo.Relaunch
open Finset
open scoped symmDiff Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p n r : ℕ} {S S₀ : Selection r} {u : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {a : Layout p S n} {c : Upper (Fin n)}
  {θ φ : Fin n → Fin n} {Δ : Set (Fin n)} {L : List (Fin n)}
  {J K H Z X Y : Selection p} {x y z w g h d : Mem Bool} {v : Addr}

/-- All pair masks use original pair numbers even if the upper
slots are moved. -/
def replace (p : ℕ) (v : Addr) (x d h : Mem Bool) :=
  tab false p (fun j => x j ^^ (d (v.1 j) && !h (v.1 j)))

def notify (p : ℕ) (x y z g : Mem Bool) :=
  tab false p (fun j => if ((x j ^^ y j) && g j) then y j else z j)

def tested (p : ℕ) (x y g : Mem Bool) :=
  tab false p (fun j => (x j ^^ y j) && g j)

def volume (p : ℕ) (x y : Mem Bool) :=
  totalN p (fun j => if x j ^^ y j then 1 else 0)

def eligible (p : ℕ) (x y z : Mem Bool) :=
  totalN p (fun j => if (x j ^^ y j) && (y j ^^ z j) then 1 else 0)

@[simp] theorem mem {j : Fin p} : j ∈ oldMark p x ↔ x j.val = true :=
  Substitute.Pool.chosen_iff

theorem replaced (b : Names a v) (s : ∀ i : Fin n, d i.val = true ↔ i ∈ L)
    (e : ∀ i : Fin n, h i.val = true ↔ i ∈ c.hidden)
    (a₀ : oldMark p x = J) :
    oldMark p (replace p v x d h) = J ∆ project a c L := by
  rw [← a₀]
  ext i
  rw [mem,replace,tab_in _ _ i.isLt,b.tip,mem_symmDiff,mem,in_project,← s,← e]
  cases x i.val <;> cases d (a.leg (i,false)).val <;> cases h (a.leg (i,false)).val <;> decide

theorem inspected (p : ℕ) (x y g : Mem Bool) :
    oldMark p (tested p x y g) = Tail.changed (oldMark p x) (oldMark p y) ∩ oldMark p g := by
  ext i
  rw [mem,tested,tab_in _ _ i.isLt,change_eq,mem_inter,mem_symmDiff]
  simp only [mem]
  cases x i.val <;> cases y i.val <;> cases g i.val <;> decide

theorem notified (p : ℕ) (x y z g : Mem Bool) :
    oldMark p (notify p x y z g) =
      align (oldMark p y) (oldMark p z) (oldMark p (tested p x y g)) := by
  ext i
  rw [mem,notify,tab_in _ _ i.isLt,align,mem_union,mem_inter,mem_sdiff]
  simp only [mem,tested,tab_in _ _ i.isLt]
  cases x i.val <;> cases y i.val <;> cases g i.val <;> cases z i.val <;> decide

theorem include_all (p : ℕ) (x y : Mem Bool) :
    oldMark p (tested p x y (fun _ => true)) = Tail.changed (oldMark p x) (oldMark p y) := by
  rw [inspected]
  exact inter_eq_left.mpr (fun _ _ => mem.mpr rfl)


end NR15.Marks
