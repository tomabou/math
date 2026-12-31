import Rank2.Meso.Phase
import Rank2.Online.Stages

/-! A phase is a fixed plan on all shapes. Its evaluator is required
only at the sizes on which the numerical contract is invoked. -/
set_option autoImplicit false
namespace Rank2.OnlineMeso
open Meso Online Polynomial

abbrev Short := ∀ (d n p m : ℕ), Phase d n p m
abbrev Band := ∀ (d n p m _k : ℕ), Phase d n p m

def ShortRated (f : Short) (l : ℕ) (ε : ℝ) :=
  ∃ D : ℝ, ∃ H : ℕ[X], 0 < D ∧ ∀ d n p m, Stage.Size d n p m l →
    ∃ w : ℕ, PhaseOK (f d n p m) 0 w H ∧ (w : ℝ) ≤ D*(width m : ℝ)^(5/2+ε)

abbrev ShortEC (f : Short) (l c : ℕ) :=
  ∀ d n p m, Stage.Size d n p m l →
    EC (f d n p m) (c*limit (m+1)) (c*limit (m+1))

def Small (ε : ℝ) : Prop :=
  ∃ (f : Short) (l c : ℕ), ShortRated f l ε ∧ Nonempty (ShortEC f l c)

def BandRated (f : Band) (l : ℕ) (α γ ε : ℝ) :=
  ∃ D : ℝ, ∃ H : ℕ[X], 0 < D ∧ ∀ d n p m k,
    Stage.Size d n p m l → ⌈(width m:ℝ)^α⌉₊ ≤ k → k ≤ ⌈(width m:ℝ)^γ⌉₊ →
    ∃ w : ℕ, PhaseOK (f d n p m k) k w H ∧ (w : ℝ)*k ≤ D*(width m:ℝ)^(599/200+ε)

abbrev BandEC (f : Band) (l c : ℕ) (α γ : ℝ) :=
  ∀ d n p m k, Stage.Size d n p m l → ⌈(width m:ℝ)^α⌉₊ ≤ k → k ≤ ⌈(width m:ℝ)^γ⌉₊ →
    EC (f d n p m k) (c*limit (m+1)) (c*limit (m+1))

def Mid (α _β γ ε : ℝ) : Prop :=
  ∃ (f : Band) (l c : ℕ), BandRated f l α γ ε ∧ Nonempty (BandEC f l c α γ)

def High (ε : ℝ) := Mid (17/25) (91/100) (18/25) ε
def Medium (ε : ℝ) := Mid (49/100) (41/50) (17/25) ε

end Rank2.OnlineMeso
