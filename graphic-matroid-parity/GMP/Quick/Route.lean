import GMP.Quick.Step

/-! # Both branches of the binary descent -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

variable {w : ℕ} {p₀ : Atlas}
attribute [local irreducible] Tour.compose

theorem joined (le : s+w ≤ t) (bound : slot bits (s+w) (bits-i) < a.size) :
    let c := entry a (slot bits (s+w) (bits-i))
    let y := compose p₀ c L (bits+1)
    tick (L,bits,t) a i (s,w,p₀) = ((s+w,w/2,y.1),y.2+44) := by
  simp only [tick,forward_eq,Cost.bind,Cost.add,Reduction.ArrayCode.keep,ite_eq_left le,patch,branch,ret,
    decide_eq_true le,ite_true,splice,borrow_eq _ _ _ bound]
  exact Prod.ext rfl (by dsimp; omega)

theorem skipped (no : ¬ s+w ≤ t) :
    tick (L,bits,t) a i (s,w,p₀) = ((s,w/2,p₀),21) := by
  simp only [tick,forward_eq,Cost.bind,Cost.add,Reduction.ArrayCode.keep,ite_eq_right no,patch,branch,ret,
    decide_eq_false no,Bool.false_eq_true,ite_false]

def charge (b k : ℕ) := 78+91*k+(b+1)*(84+96*k)

def Follows (L Q bits : ℕ) (r : Times) (t i : ℕ) (z : Piece) :=
  let w := 2^(bits+1-i)
  z.1 ≤ t ∧ w ∣ z.1 ∧ t < z.1+w ∧ z.2.1 = w/2 ∧
    Maps L (r 0) (r z.1) z.2.2 ∧ z.2.2.1.size ≤ z.1 * Q + 1

theorem fits (before : s ≤ t) (h : t*Q ≤ 2^bits) (bound : i ≤ s*Q+1) :
    i ≤ 2^(bits+1) := by
  have := Nat.mul_le_mul_right Q before
  have : 0 < 2^bits := by positivity
  rw [pow_succ]
  omega

end GMP.Tour.Quick
