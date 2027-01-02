import NR15.Flag.Brine
import NR15.Flag.MixStorage
/-! Compiling all old-arm coefficients and all dark-to-white
fringe contacts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {a : ι → Data F} {x : ι → Ticket F}
    {q : ι → Bundle.Packet} (h₀ : Budget T)

include h₀
theorem paid_selected (e : ∀ i, (Bundle.count (q i):ℝ) ≤ T i) :
    Paid F q (selected ∘ q) T := by
  have g : Fixed F (fun p : Bundle.Packet × ℕ => Bundle.black p.1 p.2) := by circuit
  have p : Paid F q (positions ∘ q) T :=
    Fixed.enumerate (show Fixed F Bundle.count by circuit) g q h₀ e
  exact (((show Fixed F Bundle.name by circuit).paid q h₀).pair p).seq
    (Mix.paid_reindex h₀ (fun i => (Nat.cast_le.mpr (positions_le _)).trans (e i)))

theorem paid_coefficient (e : ∀ i, (Bundle.count (a i).1.1:ℝ) ≤ T i) :
    Paid F a (coefficient ∘ a) T := by
  have g : Fixed F (fun p : Data F × ℕ => debitAt p.1 p.2) := by circuit
  exact Fixed.payTab (show Fixed F (fun y : Data F => Bundle.count y.1.1) by circuit)
    (show Fixed F (fun _ : Data F => (0:F)) by circuit) g a h₀ e

theorem paid_keyed (e : ∀ i, (Bundle.count (a i).1.1:ℝ) ≤ T i) :
    Paid F a (keyed ∘ a) T :=
  pay_scatter (show Fixed F (fun y : Data F => Bundle.count y.1.1) by circuit)
    (show Fixed F (fun y : Data F × ℕ => name y.1.1.1 y.2) by circuit)
    (show Fixed F (fun y : Data F × ℕ => debitAt y.1 y.2) by circuit)
    (show Fixed F (fun _ : Data F => (fun _ : ℕ => (0:F))) by circuit)
    h₀ e

theorem paid_table (e : ∀ i, (Bundle.count (x i).2.1.1.1:ℝ) ≤ T i)
    (r : ∀ i, (Tile.cells (x i).1.1 (selected (x i).2.1.1.1):ℝ) ≤ T i) :
    Paid F x (table ∘ x) T := by
  have u := (Fixed.var (F:=F) (X:=Ticket F)).paid x h₀
  have v := u.snd.fst
  have p : Paid F x (align ∘ x) T :=
    u.fst.pair ((v.fst.fst.seq (paid_selected h₀ e)).pair
      ((v.seq (paid_keyed h₀ e)).pair u.snd.snd))
  exact p.seq (Tile.paid Fixed.var.fst.fst Fixed.var.snd.fst
    (show Fixed F (fun y : (Work F × ℕ) × ℕ => contact y.1.1 y.1.2 y.2) by circuit)
    (show Fixed F (fun _ : Work F => (fun _ _ : ℕ => (0:F))) by circuit)
    h₀ r)

end NR15.Flag.Aux.Brine
