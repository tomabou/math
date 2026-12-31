import Rank2.Eliminate.Fold

/-! Boolean simplification is also used between successive projections. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.Fold
variable {K : Type} [Field K] [DecidableEq K]

def equal (s t : Tm) : Fml :=
  if s = t then .yes else if s = .zero ∧ t = .one ∨ s = .one ∧ t = .zero then .no
  else .eq s t

def both (p q : Fml) : Fml :=
  if p = .no ∨ q = .no then .no else
  if p = .yes then q else if q = .yes then p else .and p q

def either (p q : Fml) : Fml :=
  if p = .yes ∨ q = .yes then .yes else
  if p = .no then q else if q = .no then p else .or p q

def opposite : Fml → Fml
  | .yes => .no
  | .no => .yes
  | .not q => q
  | p => .not p

def trim : Fml → Fml
  | .eq s t => equal (term s) (term t)
  | .and p q => both (trim p) (trim q)
  | .or p q => either (trim p) (trim q)
  | .not p => opposite (trim p)
  | p => p

variable (x : ℕ → K) (p q : Fml)

@[simp] theorem equal_ok (s t : Tm) : (equal s t).holds x ↔ s.eval x = t.eval x := by
  unfold equal
  split_ifs with h h
  · simp [h]
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Tm.eval]
  · exact Fml.holds_eq

@[simp] theorem both_ok : (both p q).holds x ↔ p.holds x ∧ q.holds x := by
  unfold both
  split_ifs with h hp hq
  · rcases h with rfl|rfl <;> simp
  · simp [hp]
  · simp [hq]
  · exact Fml.holds_and

@[simp] theorem either_ok : (either p q).holds x ↔ p.holds x ∨ q.holds x := by
  unfold either
  split_ifs with h hp hq
  · rcases h with rfl|rfl <;> simp
  · simp [hp]
  · simp [hq]
  · exact Fml.holds_or

@[simp] theorem opposite_ok : (opposite p).holds x ↔ ¬p.holds x := by
  cases p <;> simp [opposite]

@[simp] theorem trim_ok : (trim p).holds x ↔ p.holds x := by
  induction p <;> simp_all [trim]

end Rank2.Synth.Eliminate.Fold
