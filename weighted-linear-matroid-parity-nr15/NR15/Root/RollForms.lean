import NR15.Root.RollEyes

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

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)
local notation "box₀" => ((z₀,y,Δ) : Lens F)
local notation "paint" => color z₀
local notation "cell₀" => localSize y

variable (sent : ∀ j ∈ w.via, rank y j < (large y).2 → sentry y (rank y j) ≠ 0)
local notation "dim" => bodyLen z₀ y

def mark (z : Strip) (i : ℕ) := used z i && decide (root z i = i)
def absent (F : Type) [Field F] : Stamp F := (false,device false 0 0 0 (fun _ => 0))
def issue (x : Lens F) (i : ℕ) := if mark x.1 i then look x i else absent F
def blank (F : Type) [Field F] : Forms F := fun _ => absent F
def forms (x : Lens F) (n : ℕ) := tab (absent F) n (issue x)
def digitCost (z : Strip) (y : Vista) (n : ℕ) :=
  1 + ∑ i ∈ range n, (if mark z i then bodyLen z y i + 1 else 1)

def oneLook (F : Type) [Field F] [DecidableEq F] : Job F (Lens F × ℕ) (Stamp F) :=
  Job.toggle (fun x => mark x.1.1 x.2) (by circuit)
    (Job.fast horizon (fun x => look x.1 x.2) quick_look)
    (Job.step (fun _ => absent F) (by circuit))

def viewLine (F : Type) [Field F] [DecidableEq F] :
    Job.Body F (Lens F) (Forms F) :=
  ((oneLook F).along Prod.fst (by circuit)).seq
    (Job.step (fun x => store x.1.2 x.1.1.2 x.2) (by circuit))

theorem view_trace (x : Lens F) (n : ℕ) :
    Job.Trace (viewLine F) x (blank F) n (forms x n) (digitCost x.1 x.2.1 n) := by
  induction n with
  | zero =>
    rw [digitCost,sum_range_zero,add_zero]
    have e : forms x 0 = blank F := by funext i; simp [forms,blank]
    rw [e]
    exact .nil
  | succ n ih =>
    rw [digitCost,sum_range_succ,←add_assoc,←digitCost]
    refine .push ih ⟨(((x,n),forms x n),issue x n),⟨rfl,?_⟩,(tab_succ ..).symm,?_⟩
    · change (oneLook F).Runs (x,n) (issue x n) _
      cases c : mark x.1 n <;> simp [oneLook,Job.toggle,c,Job.step,Job.fast,issue,horizon]
    split <;> omega

end NR15.Root.Roll
