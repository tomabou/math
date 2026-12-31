import Rank2.Synth.Language

/-! Normalize identities valid in every characteristic. The compiler
uses this simplification before projection and on computed coefficients;
there is no change to the arithmetic execution on an input instance. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.Fold
variable {K : Type} [Field K]

def neg : Tm → Tm
  | .zero => .zero
  | .neg v => v
  | s => .neg s

def flip : Tm → Tm
  | .zero => .zero
  | .one => .one
  | .inv v => v
  | s => .inv s

def add (s t : Tm) : Tm :=
  if s = .zero then t else if t = .zero then s else
  if neg s = t then .zero else .add s t

def mul (s t : Tm) : Tm :=
  if s = .zero ∨ t = .zero then .zero else
  if s = .one then t else if t = .one then s else .mul s t

def term : Tm → Tm
  | .neg t => neg (term t)
  | .inv t => flip (term t)
  | .add u v => add (term u) (term v)
  | .mul u v => mul (term u) (term v)
  | t => t

variable (x : ℕ → K) (s t : Tm)

@[simp] theorem neg_ok : (neg s).eval x = -s.eval x := by cases s <;> simp [neg,Tm.eval]

@[simp] theorem flip_ok : (flip s).eval x = (s.eval x)⁻¹ := by cases s <;> simp [flip,Tm.eval]

@[simp] theorem add_ok : (add s t).eval x = s.eval x + t.eval x := by
  unfold add
  split_ifs with hs ht h
  · simp [hs,Tm.eval]
  · simp [ht,Tm.eval]
  · rw [← h,neg_ok,add_neg_cancel];rfl
  · rfl

@[simp] theorem mul_ok : (mul s t).eval x = s.eval x * t.eval x := by
  unfold mul
  split_ifs with h hs ht
  · rcases h with rfl|rfl <;> simp [Tm.eval]
  · simp [hs,Tm.eval]
  · simp [ht,Tm.eval]
  · rfl

@[simp] theorem term_ok : (term t).eval x = t.eval x := by
  induction t <;> simp_all [term,Tm.eval]

end Rank2.Synth.Eliminate.Fold
