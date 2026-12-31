import Rank2.Forest.Bands
import Rank2.Forest.Forecast

/-! A common tariff for the three shape regimes. The replication
width d is fixed at the right end of a band. The actual target gap
a may be smaller. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe

def cap (m a : ℕ) := 8*m/a + 1
def logFactor (m : ℕ) := levels m + 1
def loss (η : ℝ) (m : ℕ) := logFactor m + ⌈(width m:ℝ)^η⌉₊
def start (m : ℕ) := ⌈(width m:ℝ)^((9:ℝ)/4)⌉₊

structure Terms (single : Bool) (m a b d w u H r : ℕ) : Prop where
  pos : 0 < a
  band : a ≤ d
  narrow : d ≤ b
  bound : b ≤ width m
  cycle : Envelope (8*width m) (8*b) (8*d) w H
  epoch : Envelope (8*width m) (8*width m) (8*b) u H
  first : w ≤ a*r
  second : u ≤ b*r
  dense : width m*width m ≤ b*r
  scan : width m*b ≤ a*r
  move : (width m:ℝ)^((5:ℝ)/4) ≤ r
  inner : (width (cap m a):ℝ)^((3:ℝ)/2) ≤ r
  read : b*width (cap m a) ≤ r
  one : single = true → a = 1
  extra : single = false → (width m:ℝ)*b*(width (cap m a):ℝ)^((1:ℝ)/4) ≤ (a:ℝ)*r
  decision : single = false → (width m:ℝ)*(width (cap m a):ℝ)^((3:ℝ)/2) ≤ (a:ℝ)*r

def still (A : ℕ) (η : ℝ) (m b r Δ : ℕ) :=
  A*(loss η m)^8*(start m+b*r+Δ*r)

def phase (A : ℕ) (η : ℝ) (m r : ℕ) :=
  A*(loss η m)^8*width m*logFactor m*r

def small (ε η : ℝ) :=
  ∀ A : ℕ, ∃ (L : ℕ) (D : ℝ), 0 < D ∧ ∀ m : ℕ,
    ∃ b d w u H r, Terms true m 1 b d w u H r ∧ H ≤ L*width m ∧
      (phase A η m r:ℝ) ≤ D*(width m:ℝ)^(5/2+ε) ∧
      ∀ Δ : ℕ, (still A η m b r Δ:ℝ) ≤
        D*((width m:ℝ)^(9/4+ε)+(width m:ℝ)^(3/2+ε)*Δ)

def medium (α _β x ε η : ℝ) :=
  ∀ A : ℕ, ∃ (L : ℕ) (D : ℝ), 0 < D ∧ ∀ m a : ℕ,
    ⌈(width m:ℝ)^α⌉₊ ≤ a → a ≤ ⌈(width m:ℝ)^x⌉₊ →
    ∃ b d w u H r, Terms false m a b d w u H r ∧ H ≤ L*width m ∧
      (phase A η m r:ℝ)*a ≤ D*(width m:ℝ)^(599/200+ε)

end Rank2.Forest.Tariffs
