import FastLDMI.Rebuild.Hub

/-! # Support of a normalized row between the two endpoint prices -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {i j h k : V} {q s r : V → ℤ} {f g : V → K} {M L : Matrix V V K}
  {l : ℤ} {A : Change V K}


def trimFan (q : V → ℤ) (k : V) (l : ℤ) (f : V → K) (j : V) :=
  if j = k ∨ q j ≤ q k + 2*l then f j else 0

section
omit [Fintype V]

theorem trim_unit (q : V → ℤ) (l : ℤ) (p : f k = 1) :
    trimFan q k l f k = 1 := by simp [trimFan,p]

theorem trim_zero (q : V → ℤ) (k : V) (l : ℤ) (p : f j = 0) :
    trimFan q k l f j = 0 := by simp [trimFan,p]

theorem Ready.trim (p : Ready q k f) (l : ℤ) : Ready q k (trimFan q k l f) := by
  exact ⟨trim_unit _ _ p.unit,fun j z => p.downward j (fun x => z (trim_zero _ _ _ x))⟩

theorem trim_upper (w : 0 ≤ l) (a : trimFan q k l f j ≠ 0) :
    q j ≤ q k + 2*l := by
  by_contra x
  apply a
  rw [trimFan,if_neg (by rintro (rfl|a) <;> omega)]

theorem trim_eq (b : q k = s k) (a : ∀ j, f j ≠ 0 → q j = s j) (l : ℤ) :
    trimFan q k l f = trimFan s k l f := by
  ext j
  by_cases e : f j = 0
  · rw [trim_zero _ _ _ e,trim_zero _ _ _ e]
  rw [trimFan,trimFan,a j e,b]

end

end
end FastLDMI.Polar
