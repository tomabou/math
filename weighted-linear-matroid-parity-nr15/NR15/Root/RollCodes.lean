import NR15.Root.Highlight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

def computeJob (F : Type) [Field F] [DecidableEq F] : Job F (Wires.Code F × Mem F) (Mem F) :=
  Job.fast (fun v => v.1.1) (fun v => evaluate v.1 v.2)
    (Wires.paid_evaluate (fun x => by simp) (fun x => by simp))

abbrev PrintRun (F : Type) := Seed F × Leads F
abbrev RowLabel (F : Type) := ((PrintRun F × ℕ) × Grid F)

def codeAt (v : Seed F) (P : Leads F) (j : ℕ) := chooseCode P (!(shade v j))
def loc (x : RowLabel F) := (source x.1.1.1).2 x.1.2
def request (x : RowLabel F) :=
  (codeAt x.1.1.1 x.1.1.2 (loc x),matrix x.1.1.1 (loc x))

def bindLine (F : Type) [Field F] [DecidableEq F] : Job.Body F (PrintRun F) (Grid F) :=
  ((computeJob F).along request (by circuit)).seq
    (Job.step (fun x => store x.1.2 (loc x.1) x.2) (by circuit))

def lineRow (v : Seed F) (P : Leads F) (j : ℕ) :=
  evaluate (codeAt v P j) (matrix v j)

def rowsFee (v : Seed F) (P : Leads F) (n : ℕ) :=
  1 + ∑ i ∈ range n, ((codeAt v P ((source v).2 i)).1 + 1)

def rows (v : Seed F) (P : Leads F) (n : ℕ) :=
  Stack.fill (source v) (fun _ _ => 0) (lineRow v P) n

theorem rows_trace (v : Seed F) (P : Leads F) (n : ℕ) :
    Job.Trace (bindLine F) (v,P) (fun _ _ => 0) n (rows v P n) (rowsFee v P n) := by
  induction n with
  | zero =>
    rw [rowsFee,sum_range_zero,add_zero]
    exact .nil
  | succ n ih =>
    rw [rowsFee,sum_range_succ,← add_assoc,← rowsFee]
    exact .push ih ⟨((((v,P),n),rows v P n),lineRow v P ((source v).2 n)),⟨rfl,rfl,le_rfl⟩,
      rfl,Nat.succ_pos _⟩

end NR15.Root.Roll
