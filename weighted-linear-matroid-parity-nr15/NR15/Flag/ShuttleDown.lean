import NR15.Flag.StackFlow
import NR15.Flag.ShuttlePush
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Lift

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby

open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Root.Carve NR15.Root.Slice
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n} {ρ : Fin n → Fin n}
  {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}
  {deck : Deck F} {E clocks : Mem ℕ} {m₁ : Chart.Marks F} {y : Bunch F}


/-- Starting at level i, open j lower layers, in descending order. -/
def down (h : Pitch) (i n p r : ℕ) (y : Bunch F) : ℕ → Bunch F
  | 0 => y
  | j+1 => run (job h (i-(j+1)) n p r (down h i n p r y j))

def Prepared (h : Pitch) (i n p r : ℕ) (y : Bunch F) (j : ℕ) :=
  ∀ l, l < j → Ready (job h (i-(l+1)) n p r (down h i n p r y l)).2.2.2

theorem down_age (s : j ≠ 0) : (down h i n p r y j).2.2 (i-j) = 0 := by
  cases j with
  | zero => exact (s rfl).elim
  | succ j => rw [down,run_age,Stack.push_here]

theorem down_flow (b : i ≤ h.d+1) (t : j ≤ i) :
    Stack.Flow h.d y.2.2 (down h i n p r y j).2.2 0 0 := by
  induction j with
  | zero => exact .same _ _
  | succ j ih =>
    rw [down,run_age]
    exact (ih (by omega)).seq (.pushed _ (by omega))

theorem descend (v : Crew h i clocks task A w L J S y m₁)
    (a : ∀ l, l < i → Step n h l) (fr : Fresh h.P h.d clocks)
    (ex : S₀.Nonempty) (le : y.2.2 i ≤ h.H*h.H/4) (t : j ≤ i) :
    Prepared h i n p r y j ∧
    Crew h (i-j) clocks task A w L J S (down h i n p r y j) m₁ := by
  induction j with
  | zero => exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,v⟩
  | succ j ih =>
    obtain ⟨w₀,u₀⟩ := ih (by omega)
    have z : i-j = i-(j+1)+1 := by omega
    have e : (down h i n p r y j).2.2 (i-j) ≤ h.H*h.H/4 := by
      by_cases s : j = 0
      · subst j
        exact le
      rw [down_age s]
      exact Nat.zero_le _
    rw [z] at u₀ e
    obtain ⟨w₁,u₁⟩ := pushed u₀ (a _ (by omega)) fr ex e
    refine ⟨?_,u₁⟩
    intro l d
    rcases (Nat.lt_succ_iff.mp d).eq_or_lt with rfl|o
    · exact w₁
    exact w₀ _ o

end NR15.Stairs.Lift

