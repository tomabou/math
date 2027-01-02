import NR15.Flag.ReplayBox
import NR15.Flag.ReplayAllow
/-! Unit intervals use no amortized credit. Their columns are
the still pending ancestor trials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}

open Sluice Pulse Crossing Weave
variable {x : Lace.Source F} {d : Mem (Event F)} {c : Bool}
    {N w : ℕ} {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {Z : ℕ → Beam.Surface F N} {D : Mem (Entry F)} {J : ℕ → Fin N}
    {X : Mem Ordered.Bundle.Packet} {z W : Mem ℕ}

local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "side₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "stage₀" => (Prod.snd (Prod.snd (Prod.fst x)))
local notation "steps₀" => (depth job₀)
local notation "bound₀" => (cap job₀)
local notation "row₀" => (Prod.fst (rows job₀))
local notation "col₀" => (Prod.fst (cols job₀))
local notation "extra₀" => (Prod.fst (Prod.fst (Prod.snd x)))

def instant (δ : ℝ) (h L M : ℕ) := fee δ h L (4*(M*h))

variable {M : ℕ} (p₀ : Room x r M L)
    (one : Sluice.depth x.1.1 = 1)
    (small : (cols x.1.1).1 ≤ cap x.1.1)
    (g : Beam.Window s uid x.1.2.1 w D Z J o x.1.1)
    (track : Weave.Track (Lace.events D) x.1.2.1 w X z W)
    (probes : Mix.simple (cols x.1.1))
    (width : Weave.limit X x.1.2.1 W o (Sluice.depth x.1.1) ≤ r)
    (q : 0 < δ)

include p₀ one small g track probes width q
theorem trial : Mix.internal δ x (instant δ bound₀ L M) := by
  let a₀ := M*bound₀
  let b₀ := (M+col₀)*bound₀
  have c : col₀*M ≤ 1*a₀ := by
    rw [one_mul,Nat.mul_comm];exact Nat.mul_le_mul_left _ small
  have d : (M+col₀)*bound₀ ≤ 1*b₀ := by rw [one_mul]
  have y := p₀.quota (v:=a₀) c d
  have z : Debt.value (Pulse.rule (Lace.events D)) a₀ b₀ o steps₀ ≤ a₀ := by
    apply (Debt.ceiling ..).trans
    rw [one,one_mul]
  apply y.paid g track probes width z q
  have bound : 1 ≤ bound₀ := y.positive
  have h₁ : M*(steps₀+1) ≤ 2*a₀ := by
    rw [one,Nat.mul_comm 2 a₀]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ bound)
  have h₂ : amount M steps₀ 1 a₀ a₀ ≤ 4*a₀ := by
    rw [amount,one_mul]
    omega
  apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left 64 h₂))
  exact zero_le_one.trans (factor_ge q y.positive y.words.pos)

end NR15.Flag.Aux.Replay

