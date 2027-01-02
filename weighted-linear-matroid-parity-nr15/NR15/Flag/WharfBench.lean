import NR15.Flag.WharfLocPay
import NR15.Flag.WharfPay
import NR15.Flag.CopperActive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

variable {I L : Type} [DecidableEq I] [DecidableEq L] 
    {n k t i j : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {u : Form F} {l m : I}

abbrev Desk (F : Type) := Form F × Torch.Page F × Grid F × Mem F × TagTree.Array

def bench (v : Desk F) : Copper.Bench F :=
  let y := cargo v.1
  ((y,center v.1.2),(locator y (N v.1.2),v.2.2.1,v.2.2.2.1,Torch.base v.2.1),
    (beginAt v.1.2,(Torch.swing v.2.1).toNat),v.2.2.2.2)

theorem paid_bench {a : ι → Desk F} (t : Budget T)
    (z : ∀ i, (Deck.length (cargo (a i).1):ℝ) ≤ T i) :
    Paid F a (bench ∘ a) T := by
  have p := Fixed.var (X:=Desk F) (F:=F)
  have k := p.fst.snd
  have v := p.snd
  have g := Torch.fixed_base v.fst
  have y := (p.fst.paid a t).seq (paid_cargo t z)
  have b := (y.pair (k.fst.fst.paid a t)).seq (paid_locator t z)
  have s : Fixed F (fun i : Desk F => (Torch.swing i.2.1).toNat) :=
    ((Torch.fixed_rise v.fst).pair g).seq
      (show Fixed F (fun x : ℤ × ℤ => (x.1-x.2).toNat) by circuit)
  have h : Fixed F (fun i : Desk F => beginAt i.1.2) := by circuit
  exact (y.pair (k.snd.snd.fst.paid a t)).pair ((b.pair
    ((v.snd.fst.pair (v.snd.snd.fst.pair g)).paid a t)).pair
    (((h.pair s).pair v.snd.snd.snd).paid a t))

end NR15.Flag.Aux.Wharf
