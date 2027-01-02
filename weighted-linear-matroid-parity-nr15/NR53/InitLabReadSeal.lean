import NR53.DelayFlow

/-! Copy the opaque backing vector by one read and one write per entry, including loop control. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.ReadAudit
variable {F X Y Z R : Type} [Field F] [DecidableEq F] {q b : ℕ}

def step (F R : Type) : Code F ((Mem R × ℕ) × Mem R) (Mem R) :=
  .seq (.pair (.pair .snd (.seq .fst .snd)) (.seq .fst .get)) .put

def copy (F X R : Type) : Code F (Backing X R) (Mem R) :=
  .seq (.pair (.pair (.seq .fst .snd) (.seq (.seq .snd .snd) .fst))
    (.seq (.seq .snd .fst) .empty)) (.loop (step F R))

theorem copy_step (a : Mem R) (d : R) (n : ℕ) :
    iterations ((step F R).metered q) a (fun _ => d) n =
      (tab d n a,1+n*(q+3)) := by
  induction n with
  | zero =>
    apply Prod.ext
    · funext i
      simp [iterations,tab]
    simp [iterations]
  | succ n ih =>
    rw [iterations,ih]
    simp only [step,Code.metered,zero_add]
    rw [tab_succ,Nat.succ_mul]
    congr 1
    omega

theorem copy_eq (a : Backing X R) :
    (copy F X R).metered q a = (borrow a,copyToll q a.2.2.1) := by
  simp only [copy,Code.metered,copy_step,copyToll,zero_add,Nat.add_assoc]
  rfl

/-! Compile the boundary copy into scalar literals, read and write instructions, and counted loops. -/
section
open Scope

def literal (W : Type) : {A : Type} → Cell F A → Code F W A
  | _,.nat c => .num c
  | _,.int c => .int c
  | _,.fld c => .lit c
  | _,.bit c => .bit c
  | _,.pair a b => .pair (literal W a) (literal W b)

theorem literal_exact (a : Cell F Y) (x : X) :
    (literal X a).metered q x = (a.val,a.size) := by
  induction a with
  | pair _ _ f g => simp only [literal,Code.metered,f,g,Cell.val,Cell.size]
  | _ => rfl

def project : {A : Type} → Seal F A → Code F (A × ℕ) A
  | _,.one _ => .fst
  | _,.vec a => .seq (.pair .id (.seq (literal _ a) .empty)) (.loop (step F _))
  | _,.pair a b =>
    .pair (.seq (.pair (.seq .fst .fst) .snd) (project a))
      (.seq (.pair (.seq .fst .snd) .snd) (project b))

theorem project_exact (s : Seal F X) (n : ℕ) (x : X) :
    (project s).metered q (x,n) = (s.copy n x,s.bill q n) := by
  induction s with
  | one => rfl
  | vec a =>
    simp only [project,Code.metered,literal_exact,copy_step,zero_add,Seal.bill]
    rfl
  | pair a b j k =>
    simp only [project,Code.metered,j,k,zero_add,Seal.copy,Seal.bill]

end

end NR53.ReadAudit
