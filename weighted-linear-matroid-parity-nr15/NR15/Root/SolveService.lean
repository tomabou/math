import NR15.Root.SolveRun
import NR15.Root.TFService

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Solve
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Measure
def Service (F : Type) [Field F] [DecidableEq F] (ε C : ℝ)
    (J₀ : Job F (Measure.Request F) Port.Answer) : Prop :=
  ∀ {I J I₁ : Type} [Fintype I] [Fintype J] [Fintype I₁]
    [DecidableEq I] [DecidableEq J] [DecidableEq I₁]
    {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {M₀ : Type} [AddCommGroup M₀] [Module F M₀]
    {owner : I₁ → J} {raw : J → Finset I₁ → M₀} {u : ∀ i,Y i → M₀}
    {L : ∀ i,Y i → Finset I₁} {rank : ∀ i,Y i → ℕ} {mass : J → ℕ}
    {M : Matrix (Plain I Y) (Plain I Y) F} {W : Finset I} {o : ∀ i,Y i}
    {γ : Plain I Y → Bool} {id : Plain I Y → ℕ} {v : Port.View F}
    {d N R g : ℕ},
    Phase.Plan F owner raw u L rank mass d R g →
    Board.Setup M W o rank γ id v →
    W.card ≤ R → NoCycle (remaining M o o ∅) rank o o →
    (Begin.complex Y).card ≤ R → Port.total v ≤ N → 2*Port.black v+1 ≤ R →
    2^20 ≤ R → R ≤ N → 0 < g → g ≤ R →
    ∃ y a t,
      Exit.Done M W o rank id g a y ∧ J₀.Runs ((v,N),R,g) y t ∧
      (t:ℝ) ≤ C * N * (logFactor N:ℝ)^15 * (R:ℝ)^ε *
        Phase.budget d R g (Slots.join owner L a).card

theorem result (F : Type) [Field F] [DecidableEq F] {ε : ℝ} (p : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ J₀, Service F ε C J₀ := by
  have q : 0 < min 1 ε := lt_min zero_lt_one p
  obtain ⟨J₁,sound⟩ := TF.service (F:=F)
  obtain ⟨C,hc,J₂,service⟩ := Last.result F _ q
  refine ⟨Measure.constant C,Measure.constant_pos hc,job q J₁ J₂,?_⟩
  intro I J I₁ _ _ _ _ _ _ Y _ _ M₀ _ _ owner raw u L rank mass M W o γ id v d N R g
      data setup units nc size wide low large high cap small
  have spec : Good N R g (min 1 ε) := ⟨⟨by omega,high,cap,small,q⟩,large,min_le_left ..⟩
  exact run data spec setup units nc size wide low sound hc service q (min_le_right ..)

end NR15.Root.Board.Solve
