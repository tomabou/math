import NR15.Tier.MarketPanel
/-! The compressed tests for the entire external block are paid
by the same per-part sum as the recursive calls. -/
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

abbrev Probes (F : Type) := Atlas F × Grid F
abbrev probes (d : Desk F) := (d.atlas α β,d.left α β)
abbrev packet (x : Probes F × ℕ) : Deal.Packet F :=
  ((Atlas.handAt x.1.1 x.2,Atlas.saveAt x.1.1 x.2),Atlas.m x.1.1,x.1.2)

theorem slice_at (j : Point F) :
    Atlas.handAt (j.1.atlas α β) j.2.val = Market.hand j.1.t.pairs j.1.book j.2.val :=
  packets_eq _ _ _

theorem parcel (j : Item F) :
    packet (atPoint (probes α β) j.val) =
      (((localAt j).x,(localAt j).finish α β),j.val.1.black α β,j.val.1.left α β) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · exact hands j
  exact (congrArg (Vault.saved (j.val.1.vault α β)) (key_index j).symm).trans
    (j.val.1.saves α β (index j))

include h

theorem pay_part :
    Paced F (fun j : Item F => atPoint (probes α β) j.val)
      (fun j => Atlas.part (j.val.1.atlas α β) j.val.2.val)
      (fun j => cost α β j.val) (fun j => wait α j.val) := by
  let a := fun j : Item F => atPoint (probes α β) j.val
  let k := fun j : Item F => (localAt j).x
  let s := fun j : Item F => (localAt j).finish α β
  let D := fun j : Item F => j.val.1.black α β
  let G := fun j : Item F => j.val.1.left α β
  have p := ((show Fixed F (packet (F:=F)) by circuit).paid a
    (item_budget α β h)).congr (parcel α β)
  have b := paid_action k s D G (fun j => ((localAt j).proof α β).size)
  have v := b.grow (U:=fun j : Item F => cost α β j.val) 30634 (fun j => by
    have e := j.val.1.column_charge α β h (index j)
    rw [key_index] at e
    exact e)
  refine ((p.seq v).paced _).congr ?_
  intro j
  have l : key (index j) < Atlas.width (j.val.1.atlas α β) := (pivot (index j)).isLt
  refine (j.val.1.all_at α β (index j)).symm.trans ?_
  rw [Atlas.all,tab_in _ _ l,key_index]

theorem pay_all :
    Paced F (probes α β) (fun d => Atlas.all (d.atlas α β))
      (pay α β) (fun d => d.lag α) := by
  have n : Paid F (probes α β) Desk.n (pay α β) := Paid.input.fst.fst.fst.fst
  have v : Paid F (atPoint (probes α β)) busy (cost α β) := by
    have b : Budget (cost α β) := fun j => j.1.allot_one α β h _
    have x := (show Fixed F (fun j : Probes F × ℕ =>
      decide (0 < pairs (Atlas.handAt j.1.1 j.2))) by circuit).paid (atPoint (probes α β)) b
    refine x.congr ?_
    intro j
    exact congrArg (fun x => decide (0 < pairs x)) (slice_at α β j)
  refine visit_if α β h (probes α β) (fun _ _ => 0)
    (fun d => Atlas.part (d.atlas α β)) (Fixed.lit 0).empty.empty n v (pay_part α β h) ?_
  intro j e
  rw [Atlas.part,slice_at]
  exact ite_eq_right (of_decide_eq_false e)

end Desk
end NR15.Tier.Market
