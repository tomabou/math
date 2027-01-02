import NR15.Flag.RatesReturn
import NR15.Flag.RatesToll
import NR15.Flag.RatesPanel
import NR15.Flag.RatesRank
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
open NR53.Wedge.Spin.Deferred.Nested
variable {δ : ℝ} {n d p N H M a b t T k Q j J m r q C R B : ℕ}

/-- All charges of one opening, including the previous recorded changes.
The width for the two tables is the same. -/
theorem Shape.fare (s : Shape N H M) (dt : 0 < δ) (d₀ : δ ≤ 1) (w : n ≤ N)
    (h : 4*a+14 ≤ H) (u : 4*a+14 ≤ B) (g : H ≤ B*M) (v : H ≤ B*B)
    (e : d+2*r ≤ 128*(H*H)) (p : r ≤ 2*H*M) (j : ℕ) :
    Cargo.Reopen.Fare δ n N H a M j (reopen H a d) d r (breadth H M B d) M
      (envelope δ N H (M+j) B d) := by
  have a₁ := envelope_mono (N:=N) (H:=H) (B:=B) (k:=d) dt
    (Nat.le_add_right M j) le_rfl le_rfl
  have k : 2*r ≤ 4*(H*M) := by rw [Nat.mul_assoc] at p;omega
  have l : Tidy.bill δ N H M (reopen H a d) ≤ envelope δ N H (M+j) B d :=
    (s.bounds (k:=0) dt).tidy.trans ((s.envelope_track dt u (Nat.zero_le _) le_rfl).trans a₁)
  refine ⟨?_,(s.envelope_archive₁ dt d₀).trans a₁,s.envelope_return dt j,
    s.envelope_log dt j w,l,?_,?_,(s.envelope_rank dt d₀ v e p).trans a₁,
    s.enough_panel g e p,(s.envelope_panel dt d₀).trans a₁,
    (s.envelope_idle dt).trans a₁,l⟩
  · exact (s.bounds dt).budget.trans ((s.envelope_base dt).trans a₁)
  · exact (s.envelope_split dt u h (Nat.le_add_right _ _)).trans a₁
  exact (s.envelope_split dt u h (Nat.add_le_add_left k _)).trans a₁

end NR15.Flag.StaticCost

