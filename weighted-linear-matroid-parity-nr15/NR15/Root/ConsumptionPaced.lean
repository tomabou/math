import NR15.Root.ConsumptionPaid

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
open NR53.Substitute.Pool BandCost
variable {I : Type*} (a : I → Hybrid F) {d : ℕ} {μ : ℝ}
  (K : I → Grid F) (good : ∀ i, Window.Stored (warehouse (a i).a.d.x) (K i))
  (α : Passes F σ) (β : NR15.Tier.SignedTerminal.Solver α)
  {N R G : I → ℕ} (s : Boot.Safe d σ μ)
  (v : ∀ i, Limits (a i) d (N i) (R i) (G i))

abbrev input (N R G : I → ℕ) (i : I) := (Bare.input a K R G i,N i)

variable {j q : I → ℕ} {c : ℕ}
  (u : ∀ i, Restart.Short (warehouse (a i).a.d.x) (j i * Rounds.increment (q i)))
  (l : ∀ i, j i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))
  (e : ∀ i, q i ≤ c*((a i).a.d.t.pairs+(a i).a.d.t.rows))

include good s v u l e
set_option maxHeartbeats 2000000 in
theorem run :
    ∃ y : I → Root.Output,
      (∀ i, Root.Correct (a i).a.d.t (a i).a.d.x (G i) (y i)) ∧
      Paced F (input a K N R G) y (price a d μ (degree α β) N R G y) (Bare.waits a α) := by
  obtain ⟨z,h,p⟩ := paid a α β v s.pos
  let y := fun i => (a i).answer α β (z i)
  refine ⟨y,fun i => (a i).decode α β (h i),?_⟩
  let t := price a d μ (degree α β) N R G y
  have f (i) : Bare.bill α β d μ N R G i ≤ t i :=
    fee_bound (le_max_right 15 (Desk.degree α β))
  have x := Paced.input (F:=F) (a:=input a K N R G) (T:=t) (Q:=Bare.waits a α)
  have m := (Bare.display a K good α β s v u l e).mono f
  have r := x.fst.seq m
  have w := ((r.snd.pair x.snd).pair x.fst.snd).thenPaid p
  exact ((x.fst.fst.fst.fst.pair r.fst).pair w).thenPaid
    ((Bare.decode a α β s v z).mono f)

end NR15.Root.Consumption
