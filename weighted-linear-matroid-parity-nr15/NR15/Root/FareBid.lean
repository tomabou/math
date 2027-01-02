import NR15.Root.FareWork
import NR15.Root.FareExpand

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

variable (e' : Band.Setup N Q G H z' η' ε) (inc : η ≤ η')
local notation "λ₁" => ratio Q H ε η η'
local notation "a₁" => level N Q G H ε η
local notation "a₂" => level N Q G H ε η'
local notation "v" => kit N Q G H

variable {g₀ : Cargo.Desk F} {a' : Cache F} {c' : Gate.Board}
local notation "cost" => Haul.cost v p q
local notation "request" => (1+8*cost)
local notation "charge" => budget N Q G H ε η 1 request P.card
local notation "bird" => Band.rate Q H ε η
local notation "X" => allot Q H ε η

include e
theorem limit :
    (1000:ℝ)*(N+cost:ℕ)*bird ≤ budget N Q G H ε η 1 request i := by
  have a : (N:ℝ) ≤ Band.base N Q G := by exact_mod_cast e.n_le
  have u : 0 ≤ (cost:ℝ) := by positivity
  have b := Band.value_wide e.one H
  have r : 0 ≤ bird := zero_le_one.trans e.one
  have t := mul_le_mul_of_nonneg_left b
    (show 0 ≤ 1100*1*Band.base N Q G + 10*((request:ℕ)+i*N:ℝ) by positivity)
  unfold budget
  push_cast at t ⊢
  rw [mul_one]
  have c := mul_le_mul_of_nonneg_right a r
  have j := e.votes
  linarith only [t,c,mul_nonneg u r,
    show (0:ℝ) ≤ 2*i*marginal N Q G H ε by positivity,
    show (0:ℝ) ≤ (i:ℝ)*N*bird by positivity,r,
    show (0:ℝ) ≤ (Band.base N Q G:ℝ)*bird by positivity]

theorem low : (8*N+8:ℝ) ≤ budget N Q G H ε η 1 request i := by
  have a : (1:ℝ) ≤ N := by exact_mod_cast e.positive
  have t := le_mul_of_one_le_right (show 0 ≤ (1000:ℝ)*(N+cost:ℕ) by positivity) e.one
  have y := t.trans (limit (i:=i) (p:=p) (q:=q) e)
  push_cast at y
  linarith only [a,y,show 0 ≤ (cost:ℝ) by positivity]

theorem work (d : m ≤ N) :
    (Stroll.work m X p q:ℝ) ≤ TF.scale m * budget N Q G H ε η 1 request i := by
  have r := e.one
  have x := allot_max e
  have a : (m:ℝ) ≤ N := by exact_mod_cast d
  have y := (mul_le_mul_of_nonneg_right x (Nat.cast_nonneg p))
  have t : (m:ℝ)*q ≤ (N:ℝ)*bird*q :=
    mul_le_mul_of_nonneg_right (a.trans (le_mul_of_one_le_right (by positivity) r)) (by positivity)
  have b : (cost:ℝ) = 4*(Q:ℝ)*p + (N:ℝ)*q :=
    by change ((↑(4*Q*p + N*q:ℕ)):ℝ) = _;push_cast;rfl
  have l := limit (i:=i) (p:=p) (q:=q) e
  rw [Nat.cast_add,b] at l
  unfold Stroll.work Cargo.tariff
  push_cast
  rw [show 2*(128*(TF.scale m:ℝ)*((X:ℝ)*p + m*q)) =
    TF.scale m * (256*((X:ℝ)*p + m*q)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [l,y,t,
    show 0 ≤ (Q:ℝ)*p*bird by positivity,
    show 0 ≤ (N:ℝ)*q*bird by positivity,
    show 0 ≤ (N:ℝ)*bird by positivity]

end NR15.Root.Fare
