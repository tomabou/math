import NR15.Root.DriveRun
import NR15.Band.Totals

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}
variable (e : Band.Setup N Q G H z η ε)

def level (N Q G H : ℕ) (ε η : ℝ) : Level :=
  let v := Band.levels N Q G H ε η
  if G^5 < Q then {v with ψ := 0, ξ := 0} else v
theorem time : (level N Q G H ε η).τ = Band.rate Q H ε η := by
  unfold level; split <;> rfl
theorem cap : (level N Q G H ε η).K = Q := by
  unfold level; split <;> rfl
theorem vary (f : Running (kit N Q G H) (level N Q G H ε η) c D a) :
    Running (kit N Q G H) (level N Q G H ε η') c D a := by
  unfold level at *
  split_ifs at * <;> exact ⟨f.tag,f.store,f.fit,f.black⟩
include e
theorem context : Context (kit N Q G H) (level N Q G H ε η) := by
  have h := e.context
  unfold level; split
  · exact ⟨h.size,h.n,h.q,h.height,h.bound,h.len,h.one,le_rfl,le_rfl⟩
  exact h

theorem tariff (g : Fits Q z D) : Tariff (kit N Q G H) (level N Q G H ε η) D 5 ε := by
  have h := e.tariff g
  unfold level;split
  next u =>
    have l : Gate.Rebase.low (Gate.Track.mode (kit N Q G H)) = true :=
      decide_eq_true u
    have x := h.quote
    exact ⟨h.rates,h.quoted,⟨⟨x.size,x.rate,le_rfl,x.light,fun v => (v l).elim⟩,le_rfl,
      fun v => (v l).elim⟩⟩
  exact h
theorem rates (g : Fits Q z D) : Gate.Rates (plan N Q G H) D ε 5 (level N Q G H ε η).τ :=
  (tariff e g).rates
theorem success (f : Fits Q z D) (g : Fits Q z D') (P : Finset ℕ) (n : ℕ) :
    Gate.Track.search (plan N Q G H) D P (level N Q G H ε η).τ n +
      Gate.Track.succeeding (kit N Q G H) (level N Q G H ε η) D D' P n ≤
    budget N Q G H ε η 1 n P.card := by
  have y := e.round f g P n
  rw [time]
  unfold level
  split
  next u =>
    have l : Gate.Rebase.low (Gate.Track.mode (kit N Q G H)) = true := decide_eq_true u
    simp only [Gate.Track.succeeding,Gate.Rebase.fee,l,if_true] at y ⊢
    exact y
  exact y

end NR15.Root.Fare
