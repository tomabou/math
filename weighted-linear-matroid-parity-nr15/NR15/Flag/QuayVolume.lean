import NR15.Flag.QuayPay

/-! Static gate budget. The shortness premise bounds only the
binary length of structural depths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run
open NR15.Tier.Wire.Reader (cabinet)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  (d : Market.Desk F) (gate : ℕ)
  {M : Fold.Panel F}


variable {σ : ℝ} (h : 3/2 ≤ σ)

def Short :=
  logFactor (heightSum (world d)+1) ≤ 8*logFactor (Study.span d.t+Study.rank d.t)

theorem widths : d.n ≤ Study.span d.t ∧ dark d ≤ Study.rank d.t := by
  have r : dark d ≤ 2*d.t.rows := d.opened.rows
  have l : d.n ≤ 2*(d.t.pairs+d.t.rows) := d.q.filed.length.symm.trans_le d.opened.span
  unfold Study.rank Study.span
  omega

theorem dimensions (p : Level.Sound d.n (world d)) :
    let v := world d
    let w := Fold.book v
    Fold.Wave.rows w ≤ Study.rank d.t ∧ Fold.Wave.cols w ≤ Study.span d.t ∧
    Level.capacity v ≤ Study.rank d.t ∧ Level.width v + Level.count v + 1 ≤ Study.span d.t := by
  have c := Fold.cap p
  have r : Level.count (world d) ≤ 2*d.t.rows := d.opened.rows
  have l : Level.width (world d) ≤ 2*(d.t.pairs+d.t.rows) := d.opened.span
  have := d.t.bounds
  dsimp only [Fold.Wave.rows,Fold.Wave.cols,Fold.book,Fold.thin_count,Fold.thin_width]
  unfold Level.capacity Study.rank Study.span at *
  omega

include h
theorem volume (p : Level.Sound d.n (world d)) (g : Short d) :
    Fold.Wave.fee σ (world d) ≤ Study.fee σ d.t := by
  obtain ⟨a,b,c,e⟩ := dimensions d p
  exact Study.Witness.fee_covered _ h a b c e g

theorem room : Room d (Study.fee σ d.t) := by
  have a := Study.covers h d.t
  obtain ⟨n,r⟩ := widths d
  have v := Study.sup d.t
  exact ⟨Study.room h _,(Nat.cast_le.mpr (by unfold Study.span; omega)).trans a,
    (Nat.cast_le.mpr n).trans a,(Nat.cast_le.mpr (r.trans v.2.1)).trans a,
    (Nat.cast_le.mpr (by unfold Study.span; omega)).trans a⟩

end NR15.Flag.Ordered.Bottom.Pass.Harbor
