import NR53.TieLabMeterStage

/-! The only charged interruptions are elapsed time, observations, and exits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Meter
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}

variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {l : Answer} {a : Settings} {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

def Windows (u : ℕ) (b : NR53.Counts) (periods exits : ℕ) :=
  periods*u^7 ≤ 2*b.area + coins b + exits*u^7

theorem Windows.clock (expense : u^5*i ≤ 2*b.area) (elapsed : u^2 ≤ i) :
    Windows u b 1 0 := by
  have m := (Nat.mul_le_mul_left (u^5) elapsed).trans expense
  rw [show u^5*u^2=u^7 by ring] at m
  simp only [Windows,one_mul,zero_mul]
  omega

theorem Windows.observed (p : 0 < u) (mark : u^8 ≤ coins b) : Windows u b 1 0 := by
  have := (Nat.pow_le_pow_right p (by decide : 7 ≤ 8)).trans mark
  simp only [Windows,one_mul,zero_mul]
  omega

theorem Windows.exit (u : ℕ) (b : NR53.Counts) : Windows u b 1 1 := by
  simp [Windows]

theorem Windows.add {l : ℕ} (v : Windows u b i j) (w : Windows u f n l) :
    Windows u (b.append f) (i+n) (j+l) := by
  simp only [Windows,coins,NR53.Counts.append,Nat.add_mul] at v w ⊢
  omega

end NR53.Branched.Rescan.Period.Stock.Meter
