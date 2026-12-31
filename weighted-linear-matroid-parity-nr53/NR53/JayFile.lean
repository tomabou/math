import NR53.LadderFlush

/-! A legal order of the children can be maintained incrementally. Actual agendas use those lists, while the potential depends only on their lengths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Skew Skew.Hubs Wedge
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {β : ℕ} {Y : Mem Bool} {L : Set (Fin n)}

structure Docket (w : Look R x P) where
  bins : Bins
  files : Files w.afterHubs bins
  lengths : ∀ k < n, (bins k).1 = (shelf x k).1

def initialDocket (w : Look R x P) : w.Docket :=
  ⟨shelf x,groups_own w.next.root.lit,fun _ _ => rfl⟩

namespace Docket
variable (files : w.Docket)

def policyAt (β : ℕ) (Y : Mem Bool) : Policy F := (setup x n β,files.bins,Y)

theorem supplied (a : Allows L Y) : w.Supplies L β (files.policyAt β Y) :=
  ⟨rfl,files.files,a⟩

theorem same_backlog (a : Agenda) :
    backlog files.bins n a = backlog (shelf x) n a := by
  have e : unscanned files.bins n a.2 = unscanned (shelf x) n a.2 := by
    exact sum_congr rfl (fun j h => by rw [files.lengths _ (mem_range.mp h)])
  rw [backlog,backlog,e]

theorem same_fee (β : ℕ) (Y : Mem Bool) (z : Reserve.Queue F) :
    reserveTime (files.policyAt β Y) z = stock n x β z := by
  change backlog files.bins n z.2 * (β+1) = backlog (shelf x) n z.2 * (β+1)
  rw [files.same_backlog]

end Docket

end NR53.Front.Look
