import NR15.Tier.MarketScale

/-! Global weighted tiers. From one opened digit frame, prepare
the numerical top table and a decoding atlas. Successful port
answers decode to capped original answers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Root
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (α : Passes F σ) (β : SignedTerminal.Solver α)

variable {I : Type*} (d : I → Desk F) (j q : I → ℕ) (c : ℕ)
  (h : 3/2 ≤ σ)
  (a : ∀ i, Restart.Short (warehouse (d i).x) (j i * Rounds.increment (q i)))
  (b : ∀ i, j i ≤ c*((d i).t.pairs+(d i).t.rows))
  (e : ∀ i, q i ≤ c*((d i).t.pairs+(d i).t.rows))

include a b e
theorem short_bound (i : I) : (d i).Short (8*(c+2+1)) := by
  let N := (c+2)*((d i).t.pairs+(d i).t.rows)
  have u : (d i).n ≤ 2*((d i).t.pairs+(d i).t.rows) :=
    (d i).physical.ge.trans (d i).opened.span
  exact (d i).short_of (N:=N) (a i)
    (u.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    ((b i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((e i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) le_rfl

include h
def multiplier (σ : ℝ) (k C c : ℕ) := (1+3*(8*(c+2+1)+1))*Digit.scale σ C k

theorem expense {r p : I → ℕ} {C : ℕ} (l : ∀ i, (d i).R₀ ≤ C*r i)
    (w : ∀ i, (d i).N₀ ≤ C*p i) (i : I) :
    (d i).bill α β ≤ (multiplier σ (degree α β) C c:ℝ)*Digit.rate σ (degree α β) (r i) (p i) :=
  (d i).adjust α β h (short_bound d j q c a b e i) (l i) (w i)

theorem display {r p : I → ℕ} {C : ℕ} (l : ∀ i, (d i).R₀ ≤ C*r i)
    (w : ∀ i, (d i).N₀ ≤ C*p i) :
    Paced F (fun i => (d i).request) (fun i => ((d i).atlas α β,(d i).issued α β))
      (fun i => Digit.rate σ (degree α β) (r i) (p i))
      (fun i => Digit.lag α.delay (r i) (p i)) := by
  have v := (pay_both α β h).pull d
  exact higher_reserve (v.grow _ (expense α β d j q c h a b e l w))
    ((C+1)^α.delay) (fun i => Digit.limit_le _ (l i) (w i))

theorem recover {r p : I → ℕ} {C : ℕ} (l : ∀ i, (d i).R₀ ≤ C*r i)
    (w : ∀ i, (d i).N₀ ≤ C*p i) (y : I → Port.Answer) :
    Paid F (fun i => (((d i).request,(d i).atlas α β),y i)) (fun i => (d i).answer α β (y i))
      (fun i => Digit.rate σ (degree α β) (r i) (p i)) :=
  ((pay_decode α β h).pull (fun i => (d i,y i))).grow _
    (expense α β d j q c h a b e l w)

theorem prepare :
    Paced F (fun i => (d i).request) (fun i => ((d i).atlas α β,(d i).issued α β))
      (fun i => (d i).t.bill σ (degree α β))
      (fun i => (d i).t.limit α.delay) :=
  display α β d j q c h a b e (C:=288) (r:=fun i => (d i).t.x.rows)
    (p:=fun i => (d i).t.x.pairs) (fun i => (d i).outer_dimensions.1)
    (fun i => (d i).outer_dimensions.2)

theorem unpack (y : I → Port.Answer) :
    Paid F (fun i => (((d i).request,(d i).atlas α β),y i)) (fun i => (d i).answer α β (y i))
      (fun i => (d i).t.bill σ (degree α β)) :=
  recover α β d j q c h a b e (C:=288) (r:=fun i => (d i).t.x.rows)
    (p:=fun i => (d i).t.x.pairs) (fun i => (d i).outer_dimensions.1)
    (fun i => (d i).outer_dimensions.2) y

end Desk
end NR15.Tier.Market
