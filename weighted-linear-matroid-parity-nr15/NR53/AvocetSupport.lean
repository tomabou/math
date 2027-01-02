import NR53.EditCountLists
import NR53.UncutInstructions
import NR53.HarrierKeep

/-! Physical address zero is never an edit. At all positive addresses the support is exactly the corresponding finite-axis predicate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}
open Held.Online.Flex.Mass
variable {fine coarse : Fin n → Fin n} {l₁ l₂ p₁ p₂ : Mem ℕ} {c₁ : Fin n → F}
  {f₅ : Held.Offset F} {pr : Mem (Pile F)} {γ₁ : Filing} {j₉ : Mem ℕ}
  {φ₁ : X → ℕ → F}

theorem at_shifted {χ : Fin n → Prop} {p : ℕ → Prop} [DecidablePred p]
    (h : ¬p 0) (e : ∀ i : Fin n, p (i.val+1) ↔ χ i) (j : ℕ) :
    j ∈ (Finset.range (n+1)).filter p ↔ ∃ i : Fin n, χ i ∧ i.val+1 = j := by
  rw [mem_filter,mem_range]
  constructor
  · rintro ⟨b,y⟩
    cases j with
    | zero => exact (h y).elim
    | succ j =>
      let i : Fin n := ⟨j,Nat.lt_of_succ_lt_succ b⟩
      exact ⟨i,(e i).mp y,rfl⟩
  rintro ⟨i,q,rfl⟩
  exact ⟨Nat.succ_lt_succ i.isLt,(e i).mpr q⟩

theorem changed_at (p : Uncut.Labels fine l₁) (q : Uncut.Labels coarse l₂) (j : ℕ) :
    j ∈ alteredAt (n+1) l₁ l₂ ↔ ∃ i : Fin n, fine i ≠ coarse i ∧ i.val+1 = j := by
  apply at_shifted (p:=fun i => l₁ i ≠ l₂ i)
  · simp [p.zero,q.zero]
  intro i
  simp [p.axis,q.axis,Fin.val_inj]

theorem shifted_nonzero (p : Directions m coarse c₁ f₅) (j : ℕ) :
    j ∈ nonzeroAt (n+1) f₅ ↔ ∃ i : Fin n, c₁ i ≠ 0 ∧ i.val+1 = j := by
  apply at_shifted (p:=fun i => (f₅ i).2 ≠ 0)
  · simp [p.start]
  intro i
  simp [p.entry,Uncut.pointer]

end NR53.Front.Look.ScanEnv
