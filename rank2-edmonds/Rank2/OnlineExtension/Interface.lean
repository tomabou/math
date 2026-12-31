import Rank2.OnlineExtension.Tower

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- One procedure at all dimensions, with its input alphabet built
inside the computation. -/
abbrev Engine := ∀ (_full : Bool) (m : ℕ) {K : Type} [Field K] [DecidableEq K],
  (K → ℕ) → Buf m K → Run (ℕ × Support m)

structure Works (u : Engine) (ε D : ℝ) (P : ℕ[X]) : Prop where
  same : ∀ full m {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ) (z : Buf m K),
    Same (u full m h z) (u full m g z)
  valid : ∀ full m, ∃ w : ℕ, (w:ℝ) ≤ D*(width m:ℝ)^(exponent full ε) ∧
    ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {b : ℕ} {B : Basic m K},
      B.Small g b → UniformDense.Post (u full m (height g) B.buf) w (P.eval (m+b)) (Keeps full B)

def Target (ε : ℝ) := ∃ (u : Engine) (D : ℝ) (P : ℕ[X]), 0 < D ∧ Works u ε D P

end Rank2.OnlineExtension
