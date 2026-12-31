import Rank2.OnlineLocal.Service
import Rank2.Local.Contract
import Rank2.Online.Stages

/-! Quantifiers for the online local step. The algorithm is a
single family, depending on the desired slack. The bound on the
schedule parameter only affects the grid and the constants in
the cost estimate. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Polynomial

namespace StationRun

abbrev Family := ∀ d m p, Worker d m p

def Available (f : Family) (ε : ℝ) (l : ℕ) (D : ℝ) (P : ℕ[X]) :=
  ∀ d m p : ℕ, l * Rank2.width m ^ 2 ≤ d → 0 < m → p = 1 ∨ p = 2 →
    Rated (f d m p) D ε P

abbrev Equipped (f : Family) (l C : ℕ) :=
  ∀ d m p : ℕ, l * Rank2.width m ^ 2 ≤ d → 0 < m → p = 1 ∨ p = 2 →
    Works (f d m p) (C * limit (d+m+p+1)) (C * limit (d+m+p+1))

def Fast (ε : ℝ) : Prop :=
  ∃ f l D P C, 0 < D ∧ Available f ε l D P ∧ Nonempty (Equipped f l C)

end StationRun

abbrev Plan := ∀ d n p m _k : ℕ, Improve.Step d n p m

def Rated (f : Plan) (ε : ℝ) (E l : ℕ) (D : ℝ) (P : ℕ[X]) : Prop :=
  ∀ d n p m k : ℕ, 0 < k → k^7 ≤ E*Rank2.width m → Stage.Size d n p m l →
    ∃ w, Improve.Wins (f d n p m k) k w P ∧
      (w:ℝ) ≤ D*(Rank2.width m:ℝ)^ε*
        ((Rank2.width m:ℝ)^2+Rank2.width m*(k:ℝ)^9)

abbrev Executes (f : Plan) (C : ℕ) :=
  ∀ d n p m k, EC (f d n p m k) (C*limit (d+n+p+m+k+1)) 0

def Quick (ε : ℝ) : Prop :=
  ∀ E : ℕ, ∃ f l D P C, 0 < D ∧ Rated f ε E l D P ∧ Nonempty (Executes f C)

end Rank2.OnlineLocal
