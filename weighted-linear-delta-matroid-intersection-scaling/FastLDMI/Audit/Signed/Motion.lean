import FastLDMI.Motion.Code.Update
import FastLDMI.Micro.Run

/-!
# Integer displacement at a paid motion instruction

The varying factor in the scalar product in `Motion.Code.updateQ` is a
three-way sign.  The bounds below apply to the actual code, without
assuming that the mode, owner table, old price or time are well formed.
-/

open LDMI
namespace FastLDMI.Audit.Signed
open Motion

variable {V K : Type}

/-- A proof predicate on scalar cells. It is never tested by the program. -/
def Box (q : V → ℤ) (M : ℤ) := ∀ i, |q i| ≤ M

variable [DecidableEq V]

theorem direction (p : Decision V K) (m : V → V) (l : ℤ) (i : V) :
    (l * p.step m i = -l ∨ l * p.step m i = 0 ∨ l * p.step m i = l) ∧
    |l * p.step m i| ≤ |l| := by
  rcases p.options m i with a|a|a <;> simp [a]

theorem advance (p : Decision V K) (m : V → V) (q : V → ℤ) (l : ℤ) (i : V) :
    |p.next m q l i - q i| ≤ |l| := by
  rw [Decision.next,add_sub_cancel_left]
  exact (direction p m l i).2

variable [Field K] [DecidableEq K]

theorem update {a : Axis V} {x : Motion.Code.Live V K} {l : ℤ}
    {q : V → ℤ} {t : ℕ} (e : (Motion.Code.updateQ a K).run (x,l) q t) :
    t ≤ 256*(a.len+1) ∧ ∀ i,
      (l * x.2.step x.1.1 i = -l ∨ l * x.2.step x.1.1 i = 0 ∨
        l * x.2.step x.1.1 i = l) ∧
      |q i - x.1.2.2.2 i| ≤ |l| ∧ |q i| ≤ |x.1.2.2.2 i| + |l| := by
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨(Motion.Code.updateQ a K).bounded _,fun i =>
    ⟨(direction _ _ _ _).1,advance _ _ _ _ _,?_⟩⟩
  exact (abs_add_le _ _).trans (add_le_add le_rfl (direction _ _ _ _).2)

end FastLDMI.Audit.Signed
