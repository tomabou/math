import NR15.Tier.MarketVisit
import NR15.Tier.StudyRecord
/-! Paid construction of the per-address inputs from a digit frame. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

abbrev Request (F : Type) := NR53.Input F × Bare F
abbrev Packet (F : Type) := (ℕ × ℕ) × Book F × Census × Mem ℕ

namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α) (h : 3/2 ≤ σ)

def request : Request F := (d.t.array,Study.panel d.x)
def record : Packet F :=
  ((d.n,Digit.height d.x),d.book,census d.t.pairs d.book,reverse d.t.pairs d.book)

include h

theorem pay_book : Paid F (Desk.request (F:=F)) Desk.book (pay α β) := by
  have b := budget α β h
  have w : Paid F (Desk.request (F:=F)) (fun d => Digit.weights d.x d.t.array) (pay α β) := by
    apply Fixed.payTab (show Fixed F (fun x : Request F => x.1.pairs) by circuit) (.int 0)
      (show Fixed F (fun v : Request F × ℕ => v.1.1.2.2 v.2 - if v.1.2.2.1 v.2 then (4:ℤ) else 0)
        by circuit) _ b
    exact fun j => j.covers α β h j.pN
  have r := (Wire.Reader.paid (Desk.startAt (F:=F)) Desk.n (fun d => d.sound)).mono
    (U:=pay α β) (fun d => d.first_cost α β h)
  have m : Paid F (Desk.request (F:=F)) Desk.startAt (pay α β) :=
    ((show Fixed F (fun x : Request F => (x.2.1.2.2.1,0)) by circuit).seq
      Branched.fixed_start).paid _ b
  have l := Paid.input (F:=F) (a:=Desk.request (F:=F)) (T:=pay α β)
  exact l.snd.fst.fst.fst.pair (l.snd.fst.snd.snd.snd.snd.pair (w.pair (m.seq r)))

theorem pay_census : Paid F (fun d : Desk F => (d.t.pairs,d.book))
    (fun d => census d.t.pairs d.book) (pay α β) := by
  have b := budget α β h
  have k : Fixed F (fun x : (ℕ × Book F) × ℕ => Market.mark x.1.2 x.2) := by circuit
  have l := fun d : Desk F => d.covers α β h d.pN
  let a := fun d : Desk F => (d.t.pairs,d.book)
  exact (Gather.pay_steps Fixed.left k (show Fixed F
      (fun x : (ℕ × Book F) × ℕ => x.1.2.1 x.2) by circuit) a b l).pair
    (Gather.pay_steps Fixed.left k (show Fixed F
      (fun x : (ℕ × Book F) × ℕ => !(x.1.2.1 x.2)) by circuit) a b l)

theorem pay_reverse : Paid F
    (fun d : Desk F => ((d.t.pairs,d.book),census d.t.pairs d.book))
    (fun d => reverse d.t.pairs d.book) (pay α β) := by
  let X := (ℕ × Book F) × Census
  apply pay_plant (.num 0) (show Fixed F (fun x : X => 2*x.1.1) by circuit) (.bit true)
    (show Fixed F (fun x : X × ℕ => linear x.1.1.2 x.2) by circuit)
    (show Fixed F (fun x : X × ℕ => localAt x.1.1.2 x.1.2 x.2) by circuit)
    _ (budget α β h)
  intro d
  change (↑(2*d.t.pairs:ℕ):ℝ) ≤ _
  push_cast
  exact d.area α β h (show 2 ≤ d.R₀ by rw [d.R_eq];omega) d.pN

theorem pay_record : Paid F (Desk.request (F:=F)) record (pay α β) := by
  have b := budget α β h
  have k : Paid F (Desk.request (F:=F)) (fun d => (d.n,Digit.height d.x)) (pay α β) :=
    ((show Fixed F (fun x : Request F => (x.2.1.2.2.1.1.1.1.1.1,x.2.1.2.2.1.1.1.1.1.2)) by circuit).paid _ b).congr
      (fun d => Prod.ext d.physical rfl)
  have w := pay_book α β h
  have p : Paid F (Desk.request (F:=F)) (fun d => d.t.pairs) (pay α β) :=
    (show Fixed F (fun x : Request F => x.1.pairs) by circuit).paid _ b
  have c := (p.pair w).seq (pay_census α β h)
  exact k.pair (w.pair (c.pair (((p.pair w).pair c).seq (pay_reverse α β h))))

end Desk
end NR15.Tier.Market
