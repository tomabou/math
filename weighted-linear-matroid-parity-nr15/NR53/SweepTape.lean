import NR53.SweepWord
import NR53.HeldSight

/-! Finite segments of the held program. Concatenation preserves the numerical trace, the stored directions and the legality checks at every prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Sweep
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k p i j h r s t w c l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}

abbrev Tape (F : Type) := Mem (Command F)

def values (Q : Tape F) (B : Grid F) := scan B (fun i A => explicit A (Q i))
def frames (Q : Tape F) (z : Frame F) := scan z (fun i y => update y (Q i))
def Valid (Q : Tape F) (z : Frame F) (n : ℕ) :=
  ∀ i < n, Admits (frames Q z i) (Q i)
def stitch (Q : Tape F) (n : ℕ) (S : Tape F) : Tape F :=
  fun i => if i < n then Q i else S (i-n)

variable {Q S : Tape F}

@[simp] theorem values_zero : values Q B 0 = B := rfl
theorem values_step : values Q B (i+1) = explicit (values Q B i) (Q i) := rfl
theorem frames_step : frames Q z (i+1) = update (frames Q z i) (Q i) := rfl

@[simp] theorem shape : (frames Q z i).1 = z.1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [frames_step,dim,ih]

theorem first_values (h : k ≤ n) : values (stitch Q n S) B k = values Q B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [values_step,values_step,ih (by omega),stitch,ite_eq_left (show k < n from h)]

theorem first_frames (h : k ≤ n) : frames (stitch Q n S) z k = frames Q z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [frames_step,frames_step,ih (by omega),stitch,ite_eq_left (show k < n from h)]

theorem second_values :
    values (stitch Q n S) B (n+k) = values S (values Q B n) k := by
  induction k with
  | zero => exact first_values le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc,values_step,values_step,ih,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem second_frames :
    frames (stitch Q n S) z (n+k) = frames S (frames Q z n) k := by
  induction k with
  | zero => exact first_frames le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc,frames_step,frames_step,ih,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem Valid.join (v : Valid Q z n) (w : Valid S (frames Q z n) k) :
    Valid (stitch Q n S) z (n+k) := by
  intro i h
  by_cases a : i < n
  · rw [first_frames a.le,stitch,ite_eq_left a]
    exact v i a
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
  rw [second_frames,stitch,ite_eq_right a,Nat.add_sub_cancel_left]
  exact w l (by omega)

end NR53.Held.Online.Sweep
