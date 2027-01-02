import NR15.Tier.MarketCells
/-! The two directions of the packed address map take linear
work after a black-row scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

abbrev Tapes := ℕ × Mem Bool × Mem Bool

theorem pay_build {I : Type*} (a : I → Tapes) {T : I → ℝ}
    (b : Budget T) (l : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => Tape.build (a i).1 (a i).2.1 (a i).2.2) T := by
  have blank : Fixed F (fun _ : Tapes => Stream.blank) := by circuit
  have m : Fixed F (fun v : (Tapes × ℕ) × Stream.Index =>
      if v.1.1.2.1 v.1.2 && v.1.1.2.2 v.1.2 then Stream.append v.2 v.1.2 else v.2) := by circuit
  have n : Fixed F (fun v : (Tapes × ℕ) × Stream.Index =>
      if v.1.1.2.1 v.1.2 && !v.1.1.2.2 v.1.2 then Stream.append v.2 v.1.2 else v.2) := by circuit
  exact (Fixed.left.payScan blank m a b l).pair
    ((Fixed.left.payScan blank n a b l).pair Paid.input.snd.snd)

theorem fixed_point : Fixed F (fun z : (Vault F × ℕ) × ℕ => Vault.point z.1.1 z.1.2 z.2) := by
  circuit

namespace Desk
variable (α : Passes F σ) (β : SignedTerminal.Solver α) (h : 3/2 ≤ σ)
include h

theorem pay_dyes : Paid F (fun d : Desk F => d.vault α β)
    (fun d => Vault.dyes (d.vault α β)) (pay α β) := by
  have f : Fixed F (fun z : (Vault F × ℕ) × ℕ => decide (Vault.point z.1.1 z.1.2 z.2 ≠ 0)) :=
    fixed_point.seq (show Fixed F (fun y : F => decide (y ≠ 0)) by circuit)
  apply Fixed.flags Fixed.left.fst Fixed.left.snd f _ (budget α β h)
  intro d
  change (d.n:ℝ)*((Digit.height d.x:ℝ)+1) ≤ _
  rw [mul_comm,← Nat.cast_add_one]
  exact d.area α β h d.ht d.nN

theorem pay_units : Paid F (Desk.request (F:=F)) Desk.units (pay α β) := by
  exact pay_plant (.bit false) (show Fixed F (fun x : Request F => x.1.rows) by circuit)
    (show Fixed F (fun z : Request F × ℕ => z.1.2.1.1.2 z.2) by circuit)
    (show Fixed F (fun z : Request F × ℕ => z.1.2.1.2.2.1.1.2 z.2) by circuit)
    (.bit true) _ (budget α β h) (fun d => d.covers α β h d.rowN)

theorem pay_allowed :
    Paid F (fun d : Desk F => (d.vault α β,d.units))
      (fun d => d.allowed α β) (pay α β) := by
  exact Fixed.payTab (show Fixed F (fun z : Vault F × Mem Bool => Vault.n z.1) by circuit)
    (.bit false) (show Fixed F (fun z : (Vault F × Mem Bool) × ℕ =>
      z.1.2 z.2 || decide (Vault.off z.1.1 z.2 ≠ 0)) by circuit)
    _ (budget α β h) (fun d => d.covers α β h d.nN)

theorem pay_atlas : Paced F (Desk.request (F:=F)) (fun d => d.atlas α β)
    (pay α β) (fun d => d.lag α) := by
  have p := pay_vault α β h
  have g := (p.pair ((pay_units α β h).paced _)).thenPaid (pay_allowed α β h)
  have w := p.thenPaid (pay_dyes α β h)
  exact p.pair ((p.fst.fst.pair (g.pair w)).thenPaid
    (pay_build _ (budget α β h) (fun d => d.covers α β h d.nN)))

end Desk
end NR15.Tier.Market
