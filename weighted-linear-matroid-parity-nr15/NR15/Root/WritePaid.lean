import NR15.Root.ListTape

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

abbrev TapeArg (F : Type) := (Wins × Mem Stack) × Mem F × Stack
def write (x : TapeArg F) := listTape x.1.1 x.1.2 x.2.1 x.2.2

theorem quick_write : Quick F (fun x : TapeArg F => x.2.2.1) write := by
  have z := Index.tabQuick (show Fixed F (fun x : TapeArg F => x.2.2.1) by circuit)
    (show Fixed F (fun _ : TapeArg F => blankLabel F) by circuit)
    (show Fixed F (fun x : TapeArg F × ℕ =>
      tag x.1.1.1 x.1.1.2 x.1.2.1 (x.1.2.2.2 x.2)) by circuit)
  exact (Quick.fixed _ (by circuit)).pair z

abbrev HArg (F : Type) := Seed F × Stack

theorem quick_heads : Quick F (fun x : HArg F => x.2.1)
    (fun x => headTape x.1 x.2) :=
  Stack.paid_take (fun x => x) (by circuit)
    (show Fixed F (fun x : HArg F × ℕ => decide (up x.1.1 x.2 = x.2)) by circuit)
    (Quick.unit _) (fun _ => by simp)

abbrev MArg (F : Type) := HArg F × Wins

theorem quick_measure : Quick F (fun x : MArg F => x.1.2.1)
    (fun x => measured x.1.1 x.1.2 x.2) :=
  Stack.pay_spread (show Fixed F (fun x : MArg F × ℕ =>
    let j := up x.1.1.1 x.2
    let r := (x.1.2.2 j).2
    matrix x.1.1.1 x.2 r / matrix x.1.1.1 j r) by circuit)
    (by circuit) (by circuit) (Quick.unit _) (fun _ => by simp)

abbrev WArg (F : Type) := ((Seed F × Stack) × Stack) × Mem Bool × Mem Stack

def loose_job (F : Type) [Field F] [DecidableEq F] : Job F (WArg F) (Inventory F) :=
  ((Job.fast _ _ quick_detect).along
    (fun x => tryRows x.1.1.1 x.2.1 x.1.1.2 x.1.2) (by circuit)).seq <|
  ((Job.fast _ _ quick_heads).along (fun x => x.1.1.1) (by circuit)).seq <|
  ((Job.fast _ _ quick_measure).along (fun x => (x.1.1.1.1,x.1.2)) (by circuit)).seq <|
  (Job.step (fun x => ((x.1.1.2,x.1.1.1.2.2),x.2,x.1.2)) (by circuit)).seq
    (Job.fast _ write quick_write)

theorem loose_job_run {keys : Mem Stack}
    (a : l.1*t.1+1 ≤ n) (b : l.1+1 ≤ n) :
    (loose_job F).Runs (((v,l),t),q,keys) (writeLoose v l t q keys) n := by
  let w := (((v,l),t),q,keys)
  let z := detect (tryRows v q l t)
  let u := headTape v l
  let m := measured v l z
  have y : u.1 ≤ l.1 := Stack.take_len .. 
  exact ⟨(w,z),⟨rfl,rfl,a⟩,((w,z),u),⟨rfl,rfl,b⟩,(((w,z),u),m),⟨rfl,rfl,b⟩,
    ((z,keys),m,u),⟨rfl,by omega⟩,⟨rfl,Nat.add_le_add_right y 1 |>.trans b⟩⟩

end NR15.Root.Partition
