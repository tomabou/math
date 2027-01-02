import NR15.Gross.Cash
import NR15.Flag.SeasonPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gross


open NR53
open scoped Classical
variable {N R H m n d W j l h r b k w u v Q B A M Z t y : ℕ}
  {δ : ℝ}
local notation "L" => logFactor N

local notation "f₀" => N * logFactor N
set_option maxHeartbeats 540000
local notation "a₀" => area N R H m
variable (s : Scale N R H)

open NR15.Flag.Aux.Epoch
def bar (b N : ℕ) := 4096*(factor b N+1)
def extend (δ : ℝ) (b N : ℕ) := 5*bar b N^3 * bar b N^⌈δ⌉₊
def sum (δ : ℝ) (k b N : ℕ) :=
  10*budget N 1 + factor k N + factor b N*budget N 1 + extend δ b N

structure Ladder (δ : ℝ) (k b j l : ℕ) : Prop where
  inside : ∀ p, Sized 4194304 p → sum δ k b (total p) ≤ factor j (total p)
  outside : ∀ p, Sized 4194304 p →
    factor (3*j+2) (total p)*(1+25000*logFactor (total p)) ≤ factor l (total p)
  query : ∀ p, Sized 4194304 p → 10*logFactor (total p) ≤ factor l (total p)

open Parameters
local notation "P" => Parameters.Poly 4194304
theorem polynomial (v : ℕ) : P (fun p => factor v (total p)) :=
  (Poly.const _).mul (Poly.logs.pow v)
theorem logpoly : P (fun p => budget (total p) 1) :=
  ((Poly.const _).mul (Poly.logs.pow 12)).mul (Poly.const _)
theorem bound_sum (δ : ℝ) (k b : ℕ) : P (fun p => sum δ k b (total p)) := by
  have a : P (fun p => bar b (total p)) :=
    (Poly.const _).mul ((polynomial b).add (Poly.const 1))
  have e : P (fun p => extend δ b (total p)) :=
    ((Poly.const 5).mul (a.pow 3)).mul (a.pow _)
  exact ((((Poly.const 10).mul logpoly).add (polynomial k)).add
    ((polynomial b).mul logpoly)).add e

theorem ladder (δ : ℝ) (k b : ℕ) : ∃ j l, Ladder δ k b j l := by
  obtain ⟨j,r⟩ := (bound_sum δ k b).bound
  have g : P (fun p => factor (3*j+2) (total p)*(1+25000*logFactor (total p))) :=
    (polynomial (3*j+2)).mul
      ((Poly.const 1).add ((Poly.const 25000).mul Poly.logs))
  have h : P (fun p => 10*logFactor (total p)) := (Poly.const 10).mul Poly.logs
  obtain ⟨l,s⟩ := g.bound
  obtain ⟨i,t⟩ := h.bound
  exact ⟨j,max l i,r j le_rfl,s _ (le_max_left ..),t _ (le_max_right ..)⟩


end NR15.Gross
