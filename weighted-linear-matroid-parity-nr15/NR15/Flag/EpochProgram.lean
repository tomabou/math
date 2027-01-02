import NR15.Flag.EpochKit

/-! The external paid interface. Each operation is uniform in an
arbitrary family of calls, including calls at different dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F}

variable {p : Size} {a : Change d e} {Z : ℕ → Fin d.n → F} {π ρ : Table F}


variable (b : Kit F)

structure Program (δ : ℝ) (c : ℕ) : Prop extends Correct b δ c where
  pay_start : ∀ {I : Type} (p : I → Size) (d : I → Market.Desk F) (K : I → Grid F),
    (∀ i, Point c (p i) (d i) (K i)) →
    Paid F (fun i => data (p i) (d i) (K i))
      (fun i => b.start (p i) (d i) (K i)) (fun i => reserve δ b.k (p i))
  pay_read : ∀ {I : Type} (p : I → Size) (d : I → Market.Desk F) (K : I → Grid F)
      (s : I → b.X) (G : I → ℕ),
    (∀ i, Point c (p i) (d i) (K i)) → (∀ i, b.invariant (p i) (d i) (s i)) →
    Paid F (fun i => (data (p i) (d i) (K i),s i,G i))
      (fun i => b.read (p i) (d i) (K i) (s i) (G i)) (fun i => rate δ b.k (p i))
  pay_drop : ∀ {I : Type} (p : I → Size) {d e : I → Market.Desk F}
      (a : ∀ i, Change (d i) (e i)) (K K' : I → Grid F) (s : I → b.X),
    (∀ i, ready b c (p i) (a i) (K i) (K' i) (s i)) →
    Paid F (fun i => request b (p i) (a i) (K i) (K' i) (s i))
      (fun i => b.drop (p i) (a i) (K i) (K' i) (s i))
      (fun i => b.spent (p i) (a i) (K i) (K' i) (s i))
  pay_grow : ∀ {I : Type} (p : I → Size) {d e : I → Market.Desk F}
      (a : ∀ i, Change (d i) (e i)) (K K' : I → Grid F) (s : I → b.X)
      (ρ : I → Table F),
    (∀ i, ready b c (p i) (a i) (K i) (K' i) (s i)) →
    (∀ i, fresh b (p i) (a i) (K i) (K' i) (s i) (ρ i)) →
    Paid F (fun i => (request b (p i) (a i) (K i) (K' i) (s i),ρ i))
      (fun i => b.grow (p i) (a i) (K i) (K' i) (s i) (ρ i))
      (fun i => b.used (p i) (a i) (K i) (K' i) (s i) (ρ i))

end NR15.Flag.Aux.Epoch

