import NR15.Tier.VfRecord
import NR15.Tier.VdCheap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Sight
variable (a : Sight F) (α : Passes F σ) (β : SignedTerminal.Solver α)

abbrev Pre (F : Type) := Packet F × ℕ × Mini.Packet F
abbrev packetAt (x : Pre F × ℕ) := packets x.1.1.2.1 x.1.1.2.2.1 x.2
abbrev localAt (j : Item F) : Cell F := j.val.1.d.localize (index j)

theorem hands (j : Item F) :
    (packetAt (atPoint record j),Mini.page j.val.1.X j.val.1.win) = Mini.raw (localAt j) j.val.1.win := by
  change (packets j.val.1.liteBook (census j.val.1.d.t.pairs j.val.1.liteBook) j.val.2.val,_) = _
  rw [packets_eq,← key_index j]
  rfl

theorem item_budget : Budget (fun j : Item F => cost α β j) :=
  fun j => j.val.1.allot_one α β _

theorem cell_test : Paid F (atPoint (record (F:=F))) busy (cost α β) := by
  apply ((show Fixed F (fun x : Pre F × ℕ =>
    decide (0 < pairs (packetAt x)) && decide (rows (packetAt x) ≤ x.1.2.1)) by
      circuit).paid _ (show Budget (cost α β) from fun j => j.1.allot_one α β _)).congr
  intro j
  change (decide (0 < pairs (packets j.1.liteBook (census j.1.d.t.pairs j.1.liteBook) _)) &&
    decide (rows (packets j.1.liteBook (census j.1.d.t.pairs j.1.liteBook) _) ≤ j.1.gate)) = _
  rw [packets_eq,busy,Narrow.accepted]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  rfl

variable (h : 3/2 ≤ σ)
include h

theorem cell_step :
    Paced F (fun j : Item F => atPoint record j.val)
      (fun j => j.val.1.cell α β j.val.2.val)
      (fun j => cost α β j) (fun j => wait α j) := by
  let a := fun j : Item F => atPoint record j.val
  have b := item_budget α β
  have p : Paid F a (fun j => Mini.raw (localAt j) j.val.1.win) (fun j => cost α β j) :=
    ((show Fixed F (fun x : Pre F × ℕ => (packetAt x,x.1.2.2)) by circuit).paid a b).congr hands
  have v := Mini.pay_cell α β (localAt (F:=F)) (fun j => j.val.1.win)
    (fun j => j.val.1.full) (show 5/4 < σ by linarith)
  have t := v.grow (U:=fun j : Item F => cost α β j) 31795 (fun j => by
    have e := j.val.1.cover α β h (small_index j)
    rw [key_index] at e
    exact e)
  have l := t.cap (P:=fun j : Item F => wait α j)
    (fun j => (j.val.1.d.limit (index j)).lag_cap α.delay)
  refine ((p.paced _).seq l).congr ?_
  intro j
  have e := j.val.1.cell_eq α β (small_index j)
  rw [key_index] at e
  exact e.symm

theorem pay_vault :
    Paced F (request (F:=F)) (fun a => a.journal α β) (pay α β) (fun a => a.lag α) := by
  have z : Paid F (record (F:=F)) n (pay α β) := Paid.input.fst.fst.fst
  have c := visit_if α β record Deal.seed (fun d => d.cell α β) Desk.seed_fixed z
    (cell_test α β) (cell_step α β h) (by
      intro j y
      exact dite_eq_right (mt (j.1.accepts _ j.2.isLt).mpr (Bool.eq_false_iff.mp y)))
  have a := (pay_record α β).paced (fun d => d.lag α)
  have m := a.fst
  exact m.fst.pair (m.snd.fst.pair (m.snd.snd.fst.pair (m.snd.snd.snd.pair (a.seq c))))


end Sight
end NR15.Tier.Market
