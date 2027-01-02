import NR15.Flag.GangFrame
import NR15.Flag.GangPort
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

theorem board [NeZero n] (v : Enrolled t X S₀ n h.N h.H h.a h.b u)
    (e : h.rows = (beginAt n t.rows h.N h.H h.a u).1) :
    ∃ e : Reprice.Task (Ordinary.Name t.pairs S₀) n,
      Crew h (h.d+1) clocks e t.array.matrix (markedCost t.charge X.marks)
        X.dual X.chosen X.live (beginAt n t.rows h.N h.H h.a u).2 u.2.2.2.2 := by
  obtain ⟨τ,c,r,ρ,π,τ',Q,E',A,q,s,given,rdy,sorted,eq⟩ := v
  let y := enroll n t.rows h.N h.H h.a u
  let g := dock h.N h.H h.a (convertPort n t.rows u) c r ρ π τ' (rowBits n y.1) Q E' A
  have sf : g.bits = rowBits n h.rows := by rw [e];rfl
  have z := NR15.Blank.launch (g:=g) (T:=0) q.seats q.entire q.scene rdy given sf sorted
  have w := run (L:=u.2) (deck:=vacant F) (E:=Stack.empty) (clocks:=clocks)
    (t:=t) (X:=X) z q.orient s
  refine ⟨τ,?_⟩
  change Crew _ _ _ _ _ _ _ _ _ ((y.2.1,NR15.Blank.log F n,y.2.2),_,_) _
  change g.actual = y.2.1 at eq
  rw [← eq]
  exact w.crew

end NR15.Stairs.Gangway

