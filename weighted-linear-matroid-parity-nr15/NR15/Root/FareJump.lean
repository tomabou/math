import NR15.Root.FareScore

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

variable {p' q' j' i' Z' n' t' l : ℕ}
local notation "kit₀" => Band.kit N Q G H
local notation "fee" => tally N Q G H m ε η
local notation "token" => ticket N Q G H m ε η
local notation "cost" => score N Q G H m ε η


variable {u a₀ a₁ : ℝ} {ur f r b : ℕ}
include e
theorem last (x : Haul.cost kit₀ p q ≤ Z) (y : 0 ≤ u)
    (z : (n:ℝ) + u ≤ a₀ + token p q 0) :
    (↑(n+N):ℝ) ≤ a₀ + cost (t+1) Z 0 + ↑(f*0:ℕ) := by
  push_cast
  linarith only [score_end (t:=t) (m:=m) e x,y,z]

theorem jump (x : Haul.cost kit₀ p q + Haul.cost kit₀ p' q' + Z' ≤ 1 + Z)
    (v : i ≤ 4*(j+1))
    (y : (n:ℝ) + u ≤ a₀ + token p q i)
    (z : (T:ℝ) + a₁ ≤ u + token p q i + token p' q' 0)
    (w : (r:ℝ) ≤ a₁ + cost t Z' l + ↑(f*b:ℕ)) :
    (↑(n+N+(f*ur+T)+r):ℝ) ≤ a₀ + cost (t+1) Z (j+l) + ↑(f*(ur+b):ℕ) := by
  push_cast at w ⊢
  rw [mul_add]
  linarith only [score_next (m:=m) (t:=t) (l:=l) e x v,y,z,w]

theorem idle (h : 0 ≤ a₀) : (↑(0:ℕ):ℝ) ≤ a₀ + cost t Z 0 + ↑(f*0:ℕ) :=
  le_trans Nat.cast_zero.le (add_nonneg (add_nonneg h (score_pos e ..)) (Nat.cast_nonneg _))

end NR15.Root.Fare
