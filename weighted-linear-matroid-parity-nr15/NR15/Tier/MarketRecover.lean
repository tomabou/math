import NR15.Tier.MarketOutput
/-! Unpacking every chosen label and surviving singleton costs
only one scan of all pair slots by the original black width. -/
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

abbrev Response (F : Type) [Field F] [DecidableEq F] := Desk F × Port.Answer
abbrev Reader (F : Type) := ((Request F × Atlas F) × Port.Answer) × Mem ℕ
def decodeReq (z : Response F) := ((z.1.request,z.1.atlas α β),z.2)
abbrev readReq (z : Response F) : Reader F :=
  (decodeReq α β z,Atlas.roots (z.1.atlas α β))

def checkAt (z : Reader F) (j k : ℕ) :=
  let a := z.1.1.2
  let r := z.1.2.2.1 (z.2 (Market.mark (Vault.b a.1) j))
  let L := if r = 0 then ((0,fun _ => 0):Ids) else Vault.cost a.1 (Atlas.src a (r-1))
  decide (k < L.1) && decide (L.2 k = j)

variable (h : 3/2 ≤ σ)
include h

theorem pay_mask : Paid F (decodeReq α β)
    (fun z => Atlas.mask (z.1.atlas α β) z.2 z.1.t.pairs) (fun z => z.1.bill α β) := by
  have b := (budget α β h).pull (Prod.fst (α:=Desk F) (β:=Port.Answer))
  have a := Paid.input (F:=F) (a:=decodeReq α β) (T:=fun z => z.1.bill α β)
  have k := a.pair (a.fst.snd.seq ((pay_roots α β h).pull Prod.fst))
  apply k.seq
  apply Fixed.flags (show Fixed F (fun x : Reader F => x.1.1.1.1.pairs) by circuit)
    (show Fixed F (fun x : Reader F => 2*Atlas.height x.1.1.2+2) by circuit)
    (show Fixed F (fun x : (Reader F × ℕ) × ℕ => checkAt x.1.1 x.1.2 x.2) by circuit)
    (readReq α β) b
  rintro ⟨d,z⟩
  change (d.t.pairs:ℝ)*((↑(2*Digit.height d.x+2:ℕ):ℝ)+1) ≤ _
  rw [mul_comm,← Nat.cast_add_one]
  exact d.area α β h (by rw [d.R_eq];omega) d.pN

theorem pay_decode : Paid F (decodeReq α β) (fun z => z.1.answer α β z.2)
    (fun z => z.1.bill α β) := by
  have b := (budget α β h).pull (Prod.fst (α:=Desk F) (β:=Port.Answer))
  have a := Paid.input (F:=F) (a:=decodeReq α β) (T:=fun z => z.1.bill α β)
  have t := Fixed.payTab (show Fixed F (Atlas.width (F:=F)) by circuit) (.num 0)
    (show Fixed F (fun z : Atlas F × ℕ => Tape.loc z.1.2 z.2) by circuit)
    (maps α β) (budget α β h) (fun d => d.covers α β h d.nN)
  have s := a.fst.snd.seq (t.pull Prod.fst)
  have g := a.fst.fst.snd
  have m := a.fst.fst.fst.fst.fst.pair
    (g.fst.fst.snd.pair (g.fst.snd.snd.fst.fst.snd.pair s))
  exact (m.pair (a.snd.pair (pay_mask α β h))).seq
    (Port.paid _ b (fun z => z.1.covers α β h z.1.rowN))

end Desk
end NR15.Tier.Market
