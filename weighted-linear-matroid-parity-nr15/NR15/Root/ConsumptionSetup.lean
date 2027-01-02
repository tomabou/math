import NR15.Root.MeasureGood
import NR15.Root.NoCycle
import NR15.Tier.MixContact
import NR15.Tier.MixTone
import NR15.Tier.MixMass
import NR15.Tier.MixBand
import NR15.Tier.MixDecode
import NR15.Tier.MixBlack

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

theorem setup (R : ℕ) :
    Board.Setup (b.matrix α β) b.a.d.singles (b.o α β) (b.rank α β) (b.ink α β)
      (b.idAt α β) (b.output α β R) :=
  ⟨b.port α β R,(b.chosen α β).first,b.alt α β,b.graded α β⟩

theorem initial :
    Board.NoCycle (Board.remaining (b.matrix α β) (b.o α β) (b.o α β) ∅)
      (b.rank α β) (b.o α β) (b.o α β) := by
  have h := Tags.initial b.a.d.deployed (b.chosen α β)
    b.a.d.opened.unique b.a.d.opened.prepared.valid
  have u := Board.Machine.noCycle Tags.modeled (b.chosen α β).first
    b.a.d.c.pins h .start
  rw [← Units.empty b.a.d.m b.a.d.g]
  exact u

include lim
theorem plan :
    Board.Phase.Plan F b.a.d.O b.a.d.raw (Tags.letters (b.o α β) (b.vector α β))
      (b.labels α β) (b.rank α β) b.mass d R G := by
  refine ⟨?_,(b.chosen α β).dictionary,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_left _ b.total)
    have := lim.bounds.rows
    omega
  · intro i y h
    exact nonempty_iff_ne_empty.mpr (fun e =>
      h.ne' ((b.rank_iff α β i y).mpr ((b.empty α β i y).mp e)))
  rw [← lim.gate]
  exact b.weights α β

theorem units : b.a.d.singles.card ≤ R := by
  have h := Units.count b.a.d.c.pins (empty_subset _)
  have q := card_le_univ (b.a.d.t.read b.a.d.x).live
  rw [Fintype.card_fin] at q
  exact (Nat.le_add_right _ _).trans (h.le.trans (q.trans (by have := lim.stage; have := b.a.d.t.bounds;omega)))

end NR15.Root.Consumption
