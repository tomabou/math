import Rank2.Complete.Clock

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.Complete
open UniformResult OnlineExtension Polynomial

variable {ε : ℝ}

open Precision
variable {n p m w L D j b : ℕ} {A : Wire} {a : A ℚ}
    {r : Run (ℕ × Support m)} {P : ℕ[X]}

/-- The measure includes the original inputs as well as the actual
peak. The input size is in binary and works even for zero dimensions. -/
structure Lengths (n p : ℕ) (a : A ℚ) (r : Run (ℕ × Support m)) (b : ℕ) : Prop where
  input : Stored b A a
  dimensions : (2+n+p+m).size ≤ b
  constants : 3 ≤ b
  intermediates : r.peak ≤ b
  result : Stored b (Both Index (Mask m)) r.val
  work : r.work.size ≤ b
  arithmetic : ∀ (x y : ℚ), bits x ≤ b → bits y ≤ b →
    ∀ op, Temporary b op x y

noncomputable def allowance (P : ℕ[X]) (D j : ℕ) : ℕ[X] :=
  P + X + C 3 + C D.size + (X + C 3) * C j

theorem allowance_eq (P : ℕ[X]) (D j L : ℕ) :
    (allowance P D j).eval L = P.eval L + L + 3 + D.size + (L+3)*j := by
  simp only [allowance,eval_add,eval_C,eval_X,eval_mul]

theorem covers (h : ∀ b, L ≤ b → Stored b A a)
    (hd : (2+n+p+m).size ≤ L+3)
    (hp : r.peak ≤ P.eval L) (hr : r.val.1 ≤ n)
    (hw : r.work ≤ D*(extent n p m)^j) :
    Lengths (A:=A) n p a r ((allowance P D j).eval L) := by
  rw [allowance_eq]
  have hs := (Nat.size_le_size (hr.trans (show n ≤ 2+n+p+m by omega))).trans hd
  have ht := clock_bits hd hw
  refine ⟨h _ (by omega),by omega,by omega,by omega,?_,by omega,?_⟩
  · exact ⟨SmallTag.number (by omega),fun _ => SmallTag.flag _⟩
  · exact fun x y hx hy op => temporary (scalar hx) (scalar hy) op

end Rank2.Complete

