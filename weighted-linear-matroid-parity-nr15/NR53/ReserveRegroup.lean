import NR53.ReserveRankProgram
import NR53.ReserveOrdinal

/-! Calculate the first post in each new group and retain every nonzero secondary index of a committed direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}
variable {y₀ y₁ y₂ : Foyer F}
variable {rₐ r_b r_c : Mem ℕ} {bₐ : Mem Bool}
variable {zₐ z_b z_c : Cursor F} {pₐ : Rulebook F}

def noteTime (c : Config F) (p : Pane F) (i : ℕ) (a : Mem ℕ) :=
  let j := markAt c.1 i
  let e := p.2.1 i
  if e.1 && decide (p.2.2 i < a j) then store a j (p.2.2 i) else a

def groupStarts (c : Config F) (p : Pane F) :=
  scan (fun _ => c.2.2.1+2) (noteTime c p)

def noteOther (p : Pane F) (i : ℕ) (a : Mem Bool) :=
  let e := p.2.1 i
  if e.1 && !decide (e.2.1 = i) && !decide (e.2.2 = 0) then store a e.2.1 true else a

def otherUsed (p : Pane F) := scan (fun _ => false) (noteOther p)

theorem noteTime_lt (a : Mem ℕ) :
    noteTime c₀ p i a j < k ↔ a j < k ∨
      (p.2.1 i).1 = true ∧ p.2.2 i < k ∧ markAt c₀.1 i = j := by
  by_cases e : j = markAt c₀.1 i
  · subst j
    simp only [noteTime,Bool.and_eq_true,decide_eq_true_eq]
    split
    · rw [store_same];grind
    · grind
  simp only [noteTime,Ne.symm e,and_false,or_false]
  split
  · rw [store_other _ _ e]
  rfl

theorem groupStarts_lt (h : k ≤ c₀.2.2.1+2) :
    groupStarts c₀ p m j < k ↔
      ∃ i < m, (p.2.1 i).1 = true ∧ p.2.2 i < k ∧ markAt c₀.1 i = j := by
  induction m with
  | zero => simp [groupStarts,scan,Nat.not_lt.mpr h]
  | succ m ih =>
    change noteTime c₀ p m (groupStarts c₀ p m) j < k ↔ _
    rw [noteTime_lt,ih,Nat.exists_lt_succ_right]

theorem otherUsed_eq :
    otherUsed p m j = true ↔ ∃ i < m, (p.2.1 i).1 = true ∧ j ≠ i ∧
      (p.2.1 i).2.2 ≠ 0 ∧ (p.2.1 i).2.1 = j := by
  induction m with
  | zero => simp [otherUsed,scan]
  | succ m ih =>
    change noteOther p m (otherUsed p m) j = true ↔ _
    rw [Nat.exists_lt_succ_right,← ih]
    simp only [noteOther,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
    split
    · by_cases v : j = (p.2.1 m).2.1
      · subst j;rw [store_same];tauto
      rw [store_other _ _ v];grind
    · grind

end NR53.Reserve
