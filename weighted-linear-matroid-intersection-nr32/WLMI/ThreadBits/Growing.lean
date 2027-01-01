import Mathlib.Data.Nat.Basic

/-! # Polynomial majorants for dimension estimates -/

noncomputable section
namespace WLMI.ThreadBits

/-- A uniform polynomial upper bound on positive integer arguments. -/
def Poly (f : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ c*n^d

namespace Poly
variable {f g : ℕ → ℕ}

theorem id : Poly (fun i => i) :=
  ⟨1,1,by intro n _; simp⟩

theorem const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a,0,by intro n _; simp⟩

theorem mono (h : Poly g) (hfg : ∀ n, 1 ≤ n → f n ≤ g n) : Poly f := by
  obtain ⟨c,d,h⟩ := h
  exact ⟨c,d,fun n hn => Nat.le_trans (hfg n hn) (h n hn)⟩

theorem add (h : Poly f) (j : Poly g) : Poly fun i => f i + g i := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,j⟩ := j
  refine ⟨a+c,b+d,fun n hn => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans (h n hn) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_right ..))))
    (Nat.le_trans (j n hn) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_add_left ..))))

theorem mul (h : Poly f) (j : Poly g) : Poly fun i => f i * g i := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,j⟩ := j
  refine ⟨a*c,b+d,fun n hn => ?_⟩
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (h n hn) (j n hn)

theorem pow (h : Poly f) (e : ℕ) : Poly fun n => f n ^ e := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a^e,b*e,fun n hn => ?_⟩
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (h n hn) _

theorem sup (h : Poly f) (j : Poly g) : Poly fun n => max (f n) (g n) :=
  (h.add j).mono fun _ _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Poly
end WLMI.ThreadBits
