import FastLDMI.TS2.Chip.Install

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

variable {a : Fin n → V} {z : Layout V K n} {β : Matrix V V K}
    {α : MM.Seed} {δ : MM.Bank} {c C N : ℕ}
open Pulse (vector vector_val vector_time)

theorem limits {G D ε : ℝ} {U : ℕ}
    (r : MM.Schur.Performance α (9/4+ε) G) (u : δ.Performance ε D) (a : 0 ≤ ε)
    (b : 3*N ≤ U^4) (t : TimeSplit.factor G ε (3*N) ≤ C)
    (p : TimeSplit.fee D ε N ≤ C) (K : Type) [Field K] :
    Limit K α δ N (80+9*C*U) := by
  refine ⟨u.good,?_,?_⟩
  · intro l h y
    obtain ⟨z,g,d⟩ := Front.report_bounded r a K h (Nat.mul_le_mul_left 3 y) b t
    exact ⟨z,g,fun m i => (d m i).trans (by gcongr;omega)⟩
  intro l k v x s h f
  refine (Front.bounded_table u a K s h (show N ≤ U^4 by omega) p x f).trans ?_
  gcongr
  all_goals omega

end Chip

end
end FastLDMI.TS2
