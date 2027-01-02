import NR15.Root.Impulse

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

/-- A subtraction is paid for exactly once, and may be shared by many uses. -/
abbrev Tag (F : Type) := ℕ × ℕ × F
def direct (F : Type) [Field F] (i : ℕ) : Tag F := (i,i,0)
def value (A : Columns F) (t : Tag F) : F := A t.1 1 - t.2.2 * A t.2.1 1
abbrev Hint (F : Type) := Tag F × Finset ℕ
abbrev Log (F : Type) := List (Hint F)

def award (A : Columns F) : Log F → Option (Finset ℕ)
  | [] => none
  | (t,P)::L => if value A t = 0 then award A L else some P

def raises (S : Finset ℕ) (L : Log F) := L.map fun t => (t.1,t.2 ∪ S)

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

@[simp] theorem val_direct (A : Columns F) (i : ℕ) : value A (direct F i) = A i 1 :=
  by simp [value,direct]

@[simp] theorem award_none (A : Columns F) : award A [] = none := rfl

theorem award_step (A : Columns F) (t : Hint F) (L : Log F) :
    award A (t::L) = if value A t.1 = 0 then award A L else some t.2 := rfl

theorem award_left (m : award A L = some P) : award A (L++M) = some P := by
  induction L with
  | nil => contradiction
  | cons e L ih =>
    rw [List.cons_append,award_step]
    rw [award_step] at m
    split at m
    next q => rw [if_pos q,ih m]
    next q => rw [if_neg q,m]

theorem award_right (m : award A L = none) : award A (L++M) = award A M := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.cons_append,award_step]
    rw [award_step] at m
    split at m
    next q => rw [if_pos q,ih m]
    contradiction

theorem award_raise (A : Columns F) (P : Finset ℕ) (L : Log F) :
    award A (raises P L) = (award A L).map (· ∪ P) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change award A ((e.1,e.2 ∪ P)::raises P L) = _
    rw [award_step,award_step]
    split <;> simp_all

theorem award_absent (q : award A L = none) (v : e ∈ L) : value A e.1 = 0 := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [award_step] at q
    split at q
    next t =>
      rcases List.mem_cons.mp v with rfl|m
      · exact t
      exact ih q m
    contradiction

theorem award_some (q : award A L = some P) : ∃ e ∈ L, value A e.1 ≠ 0 ∧ P = e.2 := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [award_step] at q
    split at q
    · obtain ⟨e,n,t,b⟩ := ih q
      exact ⟨_,.tail _ n,t,b⟩
    next t => exact ⟨x,List.mem_cons_self,t,(Option.some.inj q).symm⟩

end Symbol
end NR15.Root.Flag
