import NR15.Root.StrollForward

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Place I F}

variable {rate : Rate} {look : Look} {b₁ : Bool}
local notation "beginning" => jump v rate t c d₀ p₀ q₀ true

theorem enabled (h : 0 < (deck c).1.1) : more beginning = true :=
  by simp [more,jump,span,h]

theorem fails (p : t < toll rate (p₀+look.1.1) (q₀+look.2.2))
    (r : (examine F).Runs (v,c) look n) :
    (forward δ J).Runs beginning (jump v rate t c d₀ p₀ q₀ false) n :=
  ⟨(beginning,look),⟨rfl,r⟩,Job.branch_false
    (show fits beginning look = false from decide_eq_false p.not_ge)
    ⟨rfl,(examine F).pos r⟩⟩

theorem goes (p : toll rate (p₀+look.1.1) (q₀+look.2.2) ≤ t)
    (r : (examine F).Runs (v,c) look n)
    (s : (act δ J).Runs ((v,c),d₀,look) (c',d₁) n) :
    (forward δ J).Runs beginning (jump v rate t c' d₁ (p₀+look.1.1) (q₀+look.2.2) true) n :=
  ⟨(beginning,look),⟨rfl,r⟩,Job.branch_true
    (show fits beginning look = true from decide_eq_true p)
    ⟨((beginning,look),(c',d₁)),⟨rfl,s⟩,rfl,(examine F).pos r⟩⟩

theorem run_stint (a : Job.Path (forward δ J) more beginning
    (jump v rate t c' d₁ p₁ q₁ b₁) n i) (d : i ≤ Cargo.cap c+1)
    (u : more (jump v rate t c' d₁ p₁ q₁ b₁) = false) :
    (stint δ J).Runs ((v,rate,t),span c d₀ p₀ q₀) (span c' d₁ p₁ q₁) (n+1) :=
  ⟨(beginning,Cargo.cap c+1),⟨rfl,Nat.succ_pos _⟩,
    jump v rate t c' d₁ p₁ q₁ b₁,⟨u,n,i,a,d,le_rfl⟩,rfl,Nat.succ_pos _⟩

end NR15.Root.Stroll
