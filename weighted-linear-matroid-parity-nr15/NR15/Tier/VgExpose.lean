import NR15.Tier.VgRecover
import NR15.Tier.VfStage
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Erased
variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) {N R : I → ℕ}
  {θ : I → ℝ} {δ : ℝ}
  (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v


abbrev charge (i : I) := Narrow.tariff σ (Desk.degree α β) (a i).a.d.t.x.rows
    (a i).a.d.t.x.pairs (a i).a.gate
abbrev expense (N R : I → ℕ) (θ : I → ℝ) (δ : ℝ) (i : I) :=
  charge a α β i + bill N R θ δ i
abbrev lag (i : I) := (a i).a.d.t.limit α.delay

theorem bill_le (i : I) : bill N R θ δ i ≤ expense a α β N R θ δ i := by
  apply le_add_of_nonneg_left
  unfold charge Narrow.tariff
  positivity

theorem charge_le (i : I) : charge a α β i ≤ expense a α β N R θ δ i :=
  le_add_of_nonneg_right (zero_le_one.trans ((v i).fee p))

variable (K : I → Grid F) (good : ∀ i, Window.Stored (warehouse (a i).a.d.x) (K i))
  {j q : I → ℕ} {c : ℕ}
  (h : 3/2 ≤ σ)
  (u : ∀ i, Restart.Short (warehouse (a i).a.d.x) (j i * Rounds.increment (q i)))
  (l : ∀ i, j i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
  (e : ∀ i, q i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
include u l e h good

theorem display :
    Paced F (request a R K) (fun i => (maps a α β i,output a α β R i))
      (expense a α β N R θ δ) (lag a α) := by
  have z := Paced.input (F:=F) (a:=request a R K)
    (T:=expense a α β N R θ δ) (Q:=lag a α)
  have y := Narrow.at_bare α β (fun i => (a i).a) K good j q c h u l e
  have x := z.fst.fst.seq (y.mono (charge_le a α β p v))
  have xt := x.congr (fun i => restored (a i).a α β)
  have b := (xt.pair z.fst.fst.snd).pair z.fst.snd
  exact ((z.fst.fst.fst.fst.pair b).pair z.snd).thenPaid
    ((pay_both a α β p v).mono (bill_le a α β p v))

end Erased
end NR15.Tier.Market

