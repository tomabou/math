import NR53.RatioPanel
import NR53.ReplaceMap
import NR53.ElimTree

/-! The active block is indexed by its depth and first instruction. Both recursive calls use the same rectangular budget. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*}

structure Table (F X : Type) (I : Type*) where
  raw : I → X
  t : I → ℕ
  rule : I → Rule F
  old : Bool

abbrev Args (F X : Type) := ℕ × ℕ × ℕ × X × Grid F
namespace Table
variable (A : Table F X I)

def Calls [DecidableEq F] := Paid F
    (fun a : I × ℕ × Mem F => (A.raw a.1,a.2))
    (fun a => A.rule a.1 a.2.1 a.2.2) (fun a => (A.t a.1:ℝ))

structure Job where
  i : I
  d : ℕ
  b : ℕ
  Z : Grid F
  fit : 2^d ≤ A.t i

namespace Job
variable {A : Table F X I} (x : A.Job)

def n := 2^x.d
def half := 2^(x.d-1)
def arg : Args F X := (x.n,A.t x.i,x.b,A.raw x.i,x.Z)
def result := run A.old (A.rule x.i) (A.t x.i) x.d x.b x.Z
def time (s : ℝ) := WideChoice.tariff s x.n (A.t x.i)

omit [Field F] in
theorem pos : 0 < x.n := pow_pos (by decide) _
omit [Field F] in
theorem hpos : 0 < x.half := pow_pos (by decide) _

omit [Field F] in
theorem half_le : x.half ≤ x.n :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le x.d 1)

omit [Field F] in
theorem twice (h : 0 < x.d) : x.n = x.half+x.half := by
  unfold n half
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ,Nat.mul_two]

omit [Field F] in
theorem half_eq (h : 0 < x.d) : x.n/2 = x.half := by
  rw [x.twice h]
  omega
def left : A.Job := ⟨x.i,x.d-1,x.b,x.Z,x.half_le.trans x.fit⟩
def right : A.Job :=
  ⟨x.i,x.d-1,x.b+x.half,shift A.old x.half (A.t x.i) x.Z x.left.result,x.half_le.trans x.fit⟩

theorem at_node (h : 0 < x.d) : x.result =
    merge A.old x.half (A.t x.i) x.left.result x.right.result := by
  unfold result
  conv_lhs => rw [← Nat.sub_add_cancel h,run]
  rfl

omit [Field F] in
theorem low {s : ℝ} (hs : 2 ≤ s) : 1 ≤ x.time s :=
  WideChoice.enough_time (n:=n) (t:=fun u : A.Job => A.t u.i) pos (fun u => u.fit) hs x

theorem split (s : ℝ) (h : 0 < x.d) :
    x.left.time s + x.right.time s ≤ (2:ℝ)/2^(WideChoice.slope s-1)*x.time s := by
  change WideChoice.tariff s x.half (A.t x.i) + WideChoice.tariff s x.half (A.t x.i) ≤
    _ * WideChoice.tariff s x.n (A.t x.i)
  rw [x.twice h]
  exact WideChoice.halve ..

end Job

def tree (s : ℝ) : Fork A.Job (Args F X) (Report F) :=
  ⟨Job.d,Job.arg,Job.result,fun y => y.time s,Job.left,Job.right⟩

end Table

end NR53.Replace
