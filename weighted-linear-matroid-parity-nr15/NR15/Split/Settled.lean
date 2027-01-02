import NR15.Split.Tag

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

def Settled (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r q)
    (J : Selection p) (S : Selection r) (y : Bunch F) (m : Chart.Marks F) (b : ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : ℕ)
    (O : Parent F I n k (mates (Branched.layout task))) (D : I → Act F n)
    (book : Binder F) (side : EntryData F) (j : ℕ) (g : Part F n),
    y.1 = liveAt g book side ∧ RunAt h i clocks task A w L O D J S book side j g y.2.1 y.2.2 m ∧
    Nested.account w L J S (O.due D) = b

variable {m₁ : Chart.Marks F} {y : Bunch F} {ν : ℤ}

theorem Settled.crew (v : Settled h i clocks task A w L J S y m₁ ν) :
    Crew h i clocks task A w L J S y m₁ := by
  obtain ⟨I,t₁,t₂,k,O,D,book,side,j,g,e,x,_⟩ := v
  exact ⟨I,t₁,t₂,k,O,D,book,side,j,g,e,x⟩

theorem RunAt.settled (x : RunAt h i clocks task A w L O D J S book side j g deck E m₁)
    (e : Nested.account w L J S (O.due D) = ν) :
    Settled h i clocks task A w L J S (bunch g book side deck E) m₁ ν :=
  ⟨I,inferInstance,inferInstance,k,O,D,book,side,j,g,rfl,x,e⟩

theorem Crew.bare (v : Crew h (h.d+1) clocks task A w L J S y m₁) :
    Settled h (h.d+1) clocks task A w L J S y m₁ (Nested.account w L J S 0) := by
  obtain ⟨I,t₁,t₂,k,O,D,book,side,j,g,e,x⟩ := v
  exact ⟨I,t₁,t₂,k,O,D,book,side,j,g,e,x,by rw [(x.work.chain.bare (by omega)).due]⟩

end NR15.Stairs
