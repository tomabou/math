import NR15.Tier.MarketRecords
/-! All odd terminal calls of one WT1 read. Each active physical
class is visited once, even in the zero-black case. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (α : Passes F σ) (β : SignedTerminal.Solver α) (h : 3/2 ≤ σ)

theorem seed_fixed {X : Type} : Fixed F (fun _ : X => Deal.seed (F:=F)) := by
  simp only [Deal.seed,Stream.blank,Deal.two_tab]
  have z := Fixed.num (F:=F) (X:=X) 0
  have a := Fixed.num (F:=F) (X:=X) 1
  have d := Fixed.num (F:=F) (X:=X) 2
  have g := (Fixed.lit (F:=F) (X:=X) 0).empty.empty
  exact ((((z.pair z.empty).pair (Fixed.int 0)).empty).pair (g.pair g)).pair
    ((z.pair (z.empty.pair z.empty)).pair ((d.pair ((z.empty.put z a).put a d)).pair
      (z.empty.pair z.empty)))

abbrev packetAt (x : Market.Packet F × ℕ) := packets x.1.2.1 x.1.2.2.1 x.2
abbrev localAt (j : Item F) : Cell F := j.val.1.localize (index j)

theorem hands (j : Item F) : packetAt (atPoint record j) = (localAt j).x := by
  change packets j.val.1.book (census j.val.1.t.pairs j.val.1.book) _ = j.val.1.box (index j)
  rw [packets_eq,box,lot,key_index]
  rfl

include h

theorem item_budget : Budget (fun j : Item F => cost α β j) :=
  fun j => j.val.1.allot_one α β h _

theorem cell_test : Paid F (atPoint (Desk.record (F:=F))) busy (cost α β) := by
  apply ((show Fixed F (fun x : Market.Packet F × ℕ => decide (0 < pairs (packetAt x))) by
    circuit).paid _ (show Budget (cost α β) from fun j => j.1.allot_one α β h _)).congr
  intro j
  change decide (0 < pairs (packets j.1.book (census j.1.t.pairs j.1.book) _)) = _
  rw [packets_eq]
  rfl

theorem cell_step :
    Paced F (fun j : Item F => atPoint record j.val)
      (fun j => j.val.1.atKey α β j.val.2.val)
      (fun j => cost α β j) (fun j => wait α j) := by
  let a := fun j : Item F => atPoint record j.val
  let b := item_budget α β h
  have p : Paid F a (fun j => (localAt j).x) (fun j => cost α β j) :=
    ((show Fixed F (packetAt (F:=F)) by circuit).paid a b).congr hands
  have v := (Cell.paid α β (show 5/4 < σ by linarith)).pull localAt
  have t := v.grow (U:=fun j : Item F => cost α β j) 31795 (fun j => by
    have e := j.val.1.cover α β h (index j)
    rw [key_index] at e
    exact e)
  have l := t.cap (P:=fun j : Item F => wait α j)
    (fun j => (j.val.1.limit (index j)).lag_cap α.delay)
  refine ((p.paced _).seq l).congr ?_
  intro j
  have e := j.val.1.at_key α β (index j)
  rw [key_index] at e
  exact e.symm

theorem pay_vault :
    Paced F (Desk.request (F:=F)) (fun d => d.vault α β) (pay α β) (fun d => d.lag α) := by
  have b := budget α β h
  have n : Paid F (Desk.record (F:=F)) Desk.n (pay α β) := Paid.input.fst.fst
  have c := visit_if α β h record Deal.seed (fun d => d.atKey α β) seed_fixed n
    (cell_test α β h) (cell_step α β h) (by
      intro j y
      exact dite_eq_right (mt (j.1.active _ j.2.isLt).mpr (of_decide_eq_false y)))
  have a := (pay_record α β h).paced (fun d => d.lag α)
  exact a.fst.pair (a.snd.fst.pair (a.snd.snd.fst.pair (a.snd.snd.snd.pair (a.seq c))))

end Desk
end NR15.Tier.Market
