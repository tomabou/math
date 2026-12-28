import WeightedEdmonds.Algorithm.Input

/-!
A small family suffices to test every program and pair of exponents.
For each candidate which fails, include one field of failure. This
selection is a quantifier argument and never supplies data to the
program. It avoids any cardinality assumption on input fields.
-/
noncomputable section
namespace Cost.Transport
open RCost
open scoped Classical

abbrev Criterion := ∀ (d : ℕ) (K : Type) [Field K], Prog → ℕ → ℕ → Raw d K → Prop

abbrev Candidate := ℕ × Prog × ℕ × ℕ

structure Subject where
  K : Type
  field : Field K

attribute [instance] Subject.field

variable (R : Criterion) (P : ℕ → Prop)

def valid (a : Candidate) (F : Subject) :=
  P (ringChar F.K) → ∀ x : Raw a.1 F.K, R a.1 F.K a.2.1 a.2.2.1 a.2.2.2 x

def sample (a : Candidate) : Subject :=
  if h : ∃ F, ¬valid R P a F then h.choose else ⟨ℚ,inferInstance⟩

abbrev Cases := {a : Candidate // P (ringChar (sample R P a).K)}
abbrev Ground (i : Cases R P) := (sample R P i.val).K

theorem all_cases {d c t : ℕ} {p : Prog}
    (h : ∀ i : Cases R P, ∀ x : Raw d (Ground R P i), R d (Ground R P i) p c t x)
    (L : Type) [Field L] (hl : P (ringChar L)) (x : Raw d L) : R d L p c t x := by
  let a : Candidate := (d,p,c,t)
  have hs : valid R P a (sample R P a) := fun ha => h ⟨a,ha⟩
  have hv : ∀ F, valid R P a F := by
    by_contra! he
    rw [sample,dif_pos he] at hs
    exact he.choose_spec hs
  exact hv ⟨L,inferInstance⟩ hl x

end Cost.Transport

end
