import FastLDMI.Execution.Steps.Pass

/-! Repetition with a scalar counter. The last test and return cost two
operations. A positive counter pays the exit test and decrement. -/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

variable {H : Finset V} {n : ℕ}

def decrement (n : ℕ) : Evaluation ℕ :=
  ⟨n - 1,[.jump,.load,.literal,.compare,.branch,.arithmetic]⟩

theorem decrement_ok (n : ℕ) :
    Matches (decrement n) (Tick.pulse (Pulse.minus n 1)) := ⟨rfl,rfl⟩

noncomputable def passes (d : Axis V) (D : Data V K) (l r : List V) :
    ℕ → State V K → Evaluation (State V K)
  | 0,s => ⟨s,[.branch,.load]⟩
  | n+1,s => (decrement (n+1)).compose fun _ =>
    (passRows d D r l s false).compose fun u => passes d D l r n u

theorem passes_ok (d : Axis V) (w : s.Valid M) (e : Fan D H) (u : Row H l r) (n : ℕ) :
    Matches (passes d D l r n s) (repeatScan d D l r n s) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p : Paid D H s false := by simp [Paid]
    have h : ∀ j, j ∉ H → j ∈ r := fun k => (u.minor k).mpr
    have t : ∀ j ∈ l, j ∈ H := fun k => (u.major k).mp
    have v : Left D H s l := fun j a _ => (u.major j).mpr a
    have g := cycle_ok d w e p h t v
    rw [passes,repeatScan]
    exact Matches.thenDo (decrement_ok _) (Matches.thenDo
      (passRows_ok d w e p h u.short t) (ih g.valid))

end FastLDMI.Steps.ActiveRow
