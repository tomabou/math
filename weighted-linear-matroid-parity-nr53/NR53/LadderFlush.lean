import NR53.LadderServe
import NR53.ReserveAllowance

/-! The queue terminates lexicographically. A stale pop reduces the reserve, while a successful transaction makes at least one genuine step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

/-! A worst-case loop bound available before the scan, independent of the final active set. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}

def shelf (x : Cabinet F) := groups (litData (hopBack x).1.1)

def policy (n : ℕ) (x : Cabinet F) (β : ℕ) (a : Mem Bool) : Policy F :=
  (setup x n β,shelf x,a)

theorem supplied (a : Allows L Y₀) : w.Supplies L β (policy n x β Y₀) :=
  ⟨rfl,groups_own w.next.root.lit,a⟩

theorem shelf_le (y : Mem Bool) : unscanned (shelf x) n y ≤ n := by
  have h := unscanned_le y (litData (hopBack x).1.1)
  rw [w.next.root.lit.length] at h
  exact h

theorem ordered_le (A : Posted F (Fin n)) (β : ℕ) :
    orderedCost (setup x n β) A ≤ n*(n+1) := by
  rw [w.ordered_trials]
  have h : x.1.1.1.1.1.2 ≤ n := w.state.root.data.bound
  calc
    _ ≤ ∑ _i ∈ w.trials A, (n+1) := by
      apply sum_le_sum
      intro i _
      rw [Reserve.count]
      split <;> omega
    _ ≤ n*(n+1) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ (w.trials A))

theorem spent_le (e : w.Buffer d β u s₁ b) (h : b ≤ 3*n) :
    spentSoFar n x β s₁ u.L b ≤ ceilingWork n β d.1 := by
  have v := credit_bound (k:=b) _ e.lists
  have m := w.ordered_le u.L β
  apply Nat.mul_le_mul_left
  exact v.trans (Nat.add_le_add m (Nat.mul_le_mul_right (β+1) (by omega)))

end

/-! Flushing a queue leaves no unposted admissible axis. A later contact can activate an as yet unused part. This step retains the credit needed at the next cut. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}

structure Account (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (z : Reserve.Queue F) (b : ℕ)
    (V : w.afterHubs.Resolution) : Prop extends w.Queued d β L u z b where
  good : Delayed.Good V L w.fixedOld u
  bound : b + Delayed.due w.afterHubs u ≤ 3*n

def stock (n : ℕ) (x : Cabinet F) (β : ℕ) (z : Reserve.Queue F) :=
  reserveTime (policy n x β (fun _ => false)) z

end

end Look

end NR53.Front
