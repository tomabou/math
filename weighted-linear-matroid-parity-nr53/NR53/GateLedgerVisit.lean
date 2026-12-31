import NR53.BusyChargeEdge

/-! Attach the set of all possible explicit stops to the actual order, computed terminal table, and scan execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
variable {Q₁ : Reserve.Index} {b₁ b₂ : ℕ}
open Skew.Hubs.Guide

theorem gate_skip (r : q.state i = x) (c : q.Permitted n i) (m : q.skip i = true)
    (a : w.ranksIn = y.ranksIn) (ρ : Fin n → ℕ) :
    y.gateFund ρ ≤ w.gateFund ρ := by
  have f := c m
  rw [r] at f
  obtain ⟨z,_,b⟩ := f
  have u := w.held_skipped y z b ρ
  have l := w.cool_mono y
  have e := w.pay_roots y
  have h : y.rankFund ≤ w.rankFund := by
    rw [rankFund,rankFund,a]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ l)
  unfold gateFund testFund
  omega

end NR53.Front.Look
