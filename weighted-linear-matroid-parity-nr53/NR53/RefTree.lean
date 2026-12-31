import NR53.Reference
import NR53.PivotCode
import NR53.Binary

/-! Exact recurrence envelope for the two recursive branches. The
pivots are charged even when the result of the second child is discarded. -/
set_option autoImplicit false
namespace NR53.Reference
variable {F : Type} [Field F] [DecidableEq F]

abbrev Task (F : Type) := {x : Input F // 0 < x.rows}

def work : ℕ → ℕ
  | 0 => 1
  | m+1 => 2*work m + (m+1+1)

theorem work_eq (m : ℕ) : work m + (m+3) = 4*2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [work,pow_succ]
    omega

theorem work_floor (m : ℕ) : m+1 ≤ work m := by
  cases m <;> rw [work]
  omega

def take (x : Task F) (X : Grid F) : Task F :=
  ⟨((x.val.rows,x.val.pairs-1),X,x.val.2.2),x.property⟩

def without (x : Task F) := take x x.val.2.1
def withPair (x : Task F) :=
  take x (Pivot.contract x.val.rows (x.val.pairs-1) x.val.2.1)
def valueAt (x : Task F) := solve x.val.rows x.val.2.2 x.val.pairs x.val.2.1

noncomputable def localTime (x : Task F) : ℝ :=
  2 * (x.val.rows:ℝ) * (x.val.pairs+1:ℕ)
noncomputable def time (x : Task F) : ℝ :=
  2 * (x.val.rows:ℝ) * work x.val.pairs

noncomputable def tree (F : Type) [Field F] [DecidableEq F] :
    Fork (Task F) (Input F) Result :=
  ⟨fun x => x.val.pairs,Subtype.val,valueAt,time,without,withPair⟩

section
omit [Field F] [DecidableEq F]

theorem paid_local (F : Type) : Budget (localTime (F := F)) := by
  intro x
  unfold localTime
  have h : (1:ℝ) ≤ x.val.rows := by exact_mod_cast x.property
  have a : (1:ℝ) ≤ ((x.val.pairs+1:ℕ):ℝ) := by push_cast; simp
  exact one_le_mul_of_one_le_of_one_le (by linarith) a

theorem paid_tree (F : Type) : Budget (time (F := F)) :=
  (paid_local F).grow (fun i => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (work_floor _)) (by positivity))

end

theorem balance (x : Task F) (h : 0 < x.val.pairs) :
    time (without x) + time (withPair x) + (1-(0:ℝ))*localTime x ≤ time x := by
  change 2*(x.val.rows:ℝ)*work (x.val.pairs-1) +
    2*x.val.rows*work (x.val.pairs-1) + _*localTime x ≤ time x
  have e : work x.val.pairs = 2*work (x.val.pairs-1) + (x.val.pairs+1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h,work]
    rw [Nat.sub_add_cancel h]
  unfold localTime time
  rw [e]
  push_cast
  exact le_of_eq (by ring)

abbrev Branch (F : Type) := {x : Task F // 0 < x.val.pairs}
noncomputable def per (u : Branch F) := localTime u.val

theorem paid_gate :
    Paid F (fun u : Branch F => u.val.val)
      (fun u => let x := u.val.val
        (Pivot.possible x.rows (x.pairs-1) x.2.1,
         Pivot.contract x.rows (x.pairs-1) x.2.1)) per := by
  have t : Budget (per (F := F)) := (paid_local F).pull Subtype.val
  have z := Fixed.var (F := F) (X := Input F)
  have pre := ((z.fst.fst.pair (z.fst.snd.dec (.num 1))).pair z.snd.fst).paid
    (fun u : Branch F => u.val.val) t
  apply pre.seq
  apply Pivot.paid_pair (fun u : Branch F => u.val.val.rows) (fun u => u.val.val.pairs-1)
    (fun u => u.val.val.2.1) t
  intro u
  have a := u.property
  have b := u.val.property
  have h : 0 < 2*((u.val.val.pairs-1)+1) := by omega
  apply box_le b h le_rfl le_rfl
  unfold per localTime
  rw [Nat.sub_add_cancel a]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) u.val.val.rows]

theorem value_eq (x : Task F) (h : 0 < x.val.pairs) :
    valueAt x = prefer (Pivot.possible x.val.rows (x.val.pairs-1) x.val.2.1)
      (x.val.pairs-1) (x.val.2.2 (x.val.pairs-1)) (valueAt (without x)) (valueAt (withPair x)) := by
  unfold valueAt
  conv_lhs => rw [← Nat.sub_add_cancel h,solve]
  rfl

end NR53.Reference
