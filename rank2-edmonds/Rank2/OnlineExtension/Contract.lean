import Rank2.Assembly.Theorem
import Rank2.Online.Program
import Rank2.UniformDense.Tick

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

open UniformDense (Post)

/-- A field-generic compressed solver, given an alphabet of the indicated length. -/
abbrev Solver (d m : ℕ) := ∀ {K : Type} [Field K] [DecidableEq K],
  (K → ℕ) → Vector K d → Buf m K → Run (ℕ × Support m)

abbrev Family (c : ℕ) := ∀ (_full : Bool) (m : ℕ), Solver (capacity c m) m

structure Solves (f : Solver d m) (full : Bool) (w : ℕ) (peak : ℕ → ℕ) : Prop where
  same : ∀ {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ) (z : Vector K d) (B : Buf m K),
    Same (f h z B) (f g z B)
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {b : ℕ}
    {z : Vector K d} {B : Basic m K}, B.Small g b → Stage.Alphabet g (b+5) z.get →
    Post (f (height g) z B.buf) w (peak b) (Keeps full B)

def Rated (f : Family c) (ε D : ℝ) (P : ℕ[X]) :=
  ∀ full m, ∃ w, Solves (f full m) full w (fun b => P.eval (m+b)) ∧
    (w:ℝ) ≤ D*(width m : ℝ)^(exponent full ε)

theorem Solves.trivial {f : Solver d m} {peak : ℕ → ℕ} (h : Solves f full w peak)
    [Field K] [DecidableEq K] (z : Vector K d) (B : Basic m K)
    (hz : Function.Injective z.get) :
    let r := f (fun _ => 0) z B.buf
    Keeps full B r.val ∧ r.work ≤ w := by
  have hb : B.Small none 0 := ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  have ha := h.ok hb (z:=z) ⟨hz,fun _ => Nat.zero_le _⟩
  exact ⟨ha.val,ha.work⟩

end Rank2.OnlineExtension
