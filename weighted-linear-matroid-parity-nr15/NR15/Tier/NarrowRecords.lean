import NR15.Tier.NarrowBudget
/-! The initial packet is constructed without any global solve. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Narrow
variable (a : Narrow F) (α : Passes F σ) (β : SignedTerminal.Solver α)

abbrev source := a.d.request

theorem pay_book : Paid F (source (F:=F)) (fun a => (a.book,a.rect)) (pay α β) := by
  have b := budget α β
  have w : Paid F (source (F:=F)) (fun a => Digit.weights a.d.x a.d.t.array) (pay α β) := by
    apply Fixed.payTab (show Fixed F (fun x : Request F => x.1.pairs) by circuit) (.int 0)
      (show Fixed F (fun v : Request F × ℕ => v.1.1.2.2 v.2 - if v.1.2.2.1 v.2 then (4:ℤ) else 0)
        by circuit) _ b
    exact fun j => j.covers α β j.d.pN
  have r := (Wire.Reader.deskfront (fun a : Narrow F => a.d.startAt) n (fun a => a.d.sound)).mono
    (U:=pay α β) (fun a => a.first_cost α β)
  have m : Paid F (source (F:=F)) (fun a => a.d.startAt) (pay α β) :=
    ((show Fixed F (fun x : Request F => (x.2.1.2.2.1,0)) by circuit).seq
      Branched.fixed_start).paid _ b
  have l := Paid.input (F:=F) (a:=source (F:=F)) (T:=pay α β)
  exact (l.snd.fst.fst.fst.pair
    (l.snd.fst.snd.snd.snd.snd.pair (w.pair (m.seq r).fst))).pair (m.seq r).snd

theorem pay_census : Paid F (fun d : Narrow F => (d.d.t.pairs,d.book))
    (fun d => census d.d.t.pairs d.book) (pay α β) := by
  have b := budget α β
  have k : Fixed F (fun x : (ℕ × Book F) × ℕ => Market.mark x.1.2 x.2) := by circuit
  have l := fun d : Narrow F => d.covers α β d.d.pN
  let a := fun d : Narrow F => (d.d.t.pairs,d.book)
  exact (Gather.pay_steps Fixed.left k (show Fixed F
      (fun x : (ℕ × Book F) × ℕ => x.1.2.1 x.2) by circuit) a b l).pair
    (Gather.pay_steps Fixed.left k (show Fixed F
      (fun x : (ℕ × Book F) × ℕ => !(x.1.2.1 x.2)) by circuit) a b l)

theorem pay_reverse : Paid F
    (fun d : Narrow F => ((d.d.t.pairs,d.book),census d.d.t.pairs d.book))
    (fun d => reverse d.d.t.pairs d.book) (pay α β) := by
  let X := (ℕ × Book F) × Census
  apply pay_plant (.num 0) (show Fixed F (fun x : X => 2*x.1.1) by circuit) (.bit true)
    (show Fixed F (fun x : X × ℕ => linear x.1.1.2 x.2) by circuit)
    (show Fixed F (fun x : X × ℕ => localAt x.1.1.2 x.1.2 x.2) by circuit)
    _ (budget α β)
  intro d
  change (↑(2*d.d.t.pairs:ℕ):ℝ) ≤ _
  push_cast
  exact d.area α β (show 2 ≤ d.d.R₀ by rw [d.d.R_eq];omega) d.d.pN


theorem pay_record : Paid F (request (F:=F)) record (pay α β) := by
  have b := budget α β
  have k : Paid F (source (F:=F)) (fun a => (a.n,Digit.height a.d.x)) (pay α β) :=
    ((show Fixed F (fun x : Request F => (x.2.1.2.2.1.1.1.1.1.1,x.2.1.2.2.1.1.1.1.1.2)) by circuit).paid _ b).congr
      (fun a => Prod.ext a.d.physical rfl)
  have w := (pay_book α β).fst
  have p : Paid F (source (F:=F)) (fun a => a.d.t.pairs) (pay α β) :=
    (show Fixed F (fun x : Request F => x.1.pairs) by circuit).paid _ b
  have c := (p.pair w).seq (pay_census α β)
  have z := Paid.input (F:=F) (a:=request (F:=F)) (T:=pay α β)
  have g := k.pair (w.pair (c.pair (((p.pair w).pair c).seq (pay_reverse α β))))
  exact (z.fst.seq g).pair (z.snd.pair (z.fst.seq (pay_book α β).snd))

end Narrow
end NR15.Tier.Market

