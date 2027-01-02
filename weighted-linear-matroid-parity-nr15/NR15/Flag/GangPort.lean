import NR15.Flag.GangStart
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


open NR53.Snapshot

theorem entry [NeZero n]
    (v : Port.Ready t X S₀ u) (o : Port.Ordered u) (b₀ : Port.Monochrome u)
    (eq : n = 2*(t.pairs+S₀.card)) (room : Tilt.Limit n N H a b H)
    (wide : 13*(n+1) ≤ N) (rows : 10000*(t.rows+1) ≤ H*H) :
    Clearance n t.rows N H a u ∧ Enrolled t X S₀ n N H a b u ∧
      (beginAt n t.rows N H a u).1 ≤ 2*t.rows ∧
      (beginAt n t.rows N H a u).1 ≤ n ∧ Port.view t u.2 = X := by
  obtain ⟨n₀,h,e,c,r,ρ,π,τ,s,Q,A₀,A,p,g⟩ := v
  have nh : n₀ = n := p.width.trans eq.symm
  subst n₀
  have e := enrolled p g o b₀ room wide rows
  have d₀ : (beginAt n t.rows N H a u).1 = Fintype.card {i : Fin n // s i = true} := by
    have f : Bands.colors n u.1.2.2.1.board.2.1 = s := funext p.shelf.values.color
    rw [← f,Fintype.card_subtype]
    exact black_count _ _
  exact ⟨e.1,e.2,d₀.trans_le p.height,d₀.trans_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)),p.snapshot⟩

end NR15.Stairs.Gangway

