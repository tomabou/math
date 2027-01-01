import FastLDMI.TS2.Clock.Run
import FastLDMI.TS2.Local.Prepared
import FastLDMI.TS2.Launch.Run
import FastLDMI.TS2.Transfer.Root
import FastLDMI.TS2.Recursive.Supply
import FastLDMI.Global.Finder.RequestCode

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates

open Numeric.Dispatch
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T : ℕ}

/-- A common public depth for tree levels, batching, and coefficient computations. -/
def depth (N : ℕ) := Global.largeLimit N

/-- Total payload of the batched command sequence. -/
def cap (N a : ℕ) := 1024*(depth N+1)*(a+1)

/-- Uniform rates for all local work and time-divided updates respectively. -/
structure Budget (o : Local.Desk K) (mode : Bool) (N a E T : ℕ) : Prop where
  local_ok : o.Valid mode a E
  clock : Clock.Budget o.bank K a (cap N a) T

/-- Cost of solving the full exposed forest in dimension `a`.
The ambient axis has at most `v` cells, which the preorder traversal may
scan once per component. -/
def full (N v a E T : ℕ) :=
  100000000*(depth N+1)^2*(a+1)*(v+E+T)

abbrev Calls (K : Type) := ∀ m : ℕ, Oracle.Ask m (16*m+8) K

structure Factory where
  β : MM.Bank
  ordinary : ∀ (K : Type) [Field K] [DecidableEq K] (N m : ℕ), Local.Desk K
  weighted : ∀ (K : Type) [Field K] [DecidableEq K] (N a : ℕ), Calls K → Local.Desk K

/-- Total price of one small weighted optimization call, including the
unweighted tree run on its exposed forest. -/
def ask (β : MM.Bank) (K : Type) [Field K] (γ δ : ℝ) (N h c m E T : ℕ) :=
  c*(m+1)^2*root (m+1) + Recursive.overhead m h +
  Launch.price γ δ (12*N) (8*m+4) +
  full N (8*m+4) (8*m+4) E T +
  Transfer.toll β K (depth N) m + 1000000*(m+1)^2

def Factory.Valid (p : Factory) (K : Type) [Field K] [DecidableEq K]
    (N a h c f : ℕ) : Prop :=
  ∃ (δ γ : ℝ) (E T : ℕ → ℕ),
    Gliding.Flight.Fleet p.β δ γ ∧
    (∀ m, 0 < m → m ≤ a → Budget (p.ordinary K N m) false N (8*m+4) (E m) (T m)) ∧
    ∀ t : Calls K, (∀ m, 0 < m → m ≤ a → Oracle.Valid (t m) a
      (ask p.β K γ δ N h c m (E m) (T m)) (Oracle.all m)) →
      ∃ u v, Budget (p.weighted K N a t) true N a u v ∧ full N N a u v ≤ Tied.due N f c a

def Supply : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ h : ℕ → ℕ, Series h 0 → (∀ n, 0 < n → 0 < h n) →
    ∃ (p : Factory) (f : ℕ → ℕ), Series f ε ∧
      ∀ (K : Type) [Field K] [DecidableEq K] (N a c : ℕ), 0 < N → a ≤ N →
        p.Valid K N a (h N) c (f N)

end Rates

end
end FastLDMI.TS2
