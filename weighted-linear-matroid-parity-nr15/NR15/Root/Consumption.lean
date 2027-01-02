import NR15.Root.ConsumptionSetup
import NR15.Root.SolveService

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Consumption
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
open NR15.Flag.Ordered NR15.Root NR15.Tier.Market
open NR15.Root.Index (Job)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
    (b : Hybrid F) (α : Passes F σ) (β : NR15.Tier.SignedTerminal.Solver α)
    {d N R G : ℕ} (lim : BandCost.Limits b d N R G)
    {δ C ε : ℝ}
open NR53.Substitute.Pool
def JobSpec (F : Type) [Field F] [DecidableEq F] (ε C : ℝ)
    (J : Job F (Measure.Request F) Port.Answer) : Prop :=
  ∀ {σ : ℝ} (b : Hybrid F) (α : Passes F σ) (β : NR15.Tier.SignedTerminal.Solver α)
    {d N R G : ℕ}, BandCost.Limits b d N R G →
    ∃ y t, b.success α β G y ∧ J.Runs ((b.output α β R,N),R,G) y t ∧
      (t:ℝ) ≤ C * N * (logFactor N:ℝ)^15 * (R:ℝ)^ε *
        Board.Phase.budget d R G (chosen b.a.d.t.pairs (b.answer α β y).2.1).card

set_option maxHeartbeats 2000000 in
theorem realized {J : Job F (Measure.Request F) Port.Answer}
    (h : Board.Solve.Service F ε C J) : JobSpec F ε C J := by
  intro σ b α β d N R G lim
  have wide : Port.total (b.output α β R) ≤ N := (b.small α β).trans lim.bounds.width
  have low : 2*Port.black (b.output α β R)+1 ≤ R := by
    change 2*b.black α β+1 ≤ R
    have := b.black_bound α β
    have := lim.bounds.rows
    omega
  have size : (Board.Begin.complex (b.Y α β)).card ≤ R :=
    (b.multi α β).trans (by have := lim.bounds.rows;omega)
  have large : 2^20 ≤ R := by have := lim.stage;omega
  obtain ⟨y,a,t,⟨U,journey,cap,stop,returns⟩,run,time⟩ :=
    h (plan b α β lim) (setup b α β R) (units b lim) (initial b α β)
      size wide low large lim.high lim.low lim.count
  obtain ⟨T,path,rfl⟩ := journey.machine
  refine ⟨y,t,⟨T,a,path,cap,stop,returns⟩,run,?_⟩
  rw [b.flips α β (u:=a) (T:=T) (y:=y) returns]
  exact time

theorem result (F : Type) [Field F] [DecidableEq F] {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ J, JobSpec F ε C J := by
  obtain ⟨C,hc,J,h⟩ := Board.Solve.result F p
  exact ⟨C,hc,J,realized h⟩

end NR15.Root.Consumption
