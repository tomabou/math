import NR53.Relay
import NR53.Scalars

/-! P.26 fixed terminals of either orientation. Reserve one direct pair slot for each gate, unused when the gate is already on the row side. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}

abbrev Place (I : Type) := Terminal (Bool ⊕ I) (Bool × Bool)

def actual (X : Set I) : Set (Bool ⊕ I) := {v | Sum.elim (fun _ => True) (· ∈ X) v}

def needed (ρ : Bool → Bool) := {i | ρ i = false}

def taken (ρ : Bool → Bool) (Q : Set Bool) (X : Set I) : Set (Place I) :=
  {v | match v with
    | .inl (.inl i) => ρ i = true ∨ i ∈ Q
    | .inl (.inr x) => x ∈ X
    | .inr ((i,false),false) => ρ i = false
    | .inr ((i,false),true) => i ∈ Q
    | .inr ((_,true),false) => False
    | .inr ((i,true),true) => ρ i = true ∧ i ∈ Q}

theorem matched : Matched (taken ρ Q X) ↔ Q = needed ρ := by
  constructor
  · intro h
    ext i
    exact ⟨h (i,false) true,h (i,false) false⟩
  · rintro rfl ⟨i,(_|_)⟩ (_|_) <;> simp [taken,needed]

theorem seen (ρ : Bool → Bool) (X : Set I) :
    visible (taken ρ (needed ρ) X) = actual X := by
  ext (i|x)
  · simp [visible,taken,needed,actual]
  · rfl

variable [Fintype I] [DecidableEq I]

theorem reduce :
    NonsingularOn (relay (Bool × Bool) B) (taken ρ Q X) ↔
      Q = needed ρ ∧ NonsingularOn B (actual X) := by
  rw [relay_iff,matched]
  exact and_congr_right fun e => by rw [e,seen]

omit [DecidableEq I] in
theorem alternating (a : Alt B) : Alt (relay (Bool × Bool) B) := by
  apply Skew.alt_of_entries
  · rintro (i|⟨j,b⟩)
    · exact a.diagonal _
    · cases b <;> simp [relay]
  · rintro (i|⟨i,b⟩) (j|⟨j,c⟩)
    · exact a.entry _ _
    · simp [relay]
    · simp [relay]
    · by_cases h : i = j <;> cases b <;> cases c <;> simp [relay,h,eq_comm]

end NR53.Force
