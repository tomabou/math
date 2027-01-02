import NR15.Tier.VfView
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

theorem pay_start :
    Paid F (source (F:=F)) (fun a => Uncut.thin a.X) (pay α β) := by
  let x := fun a : Sight F => Uncut.thin a.d.startAt
  have b := budget α β
  have m : Paid F (source (F:=F)) x (pay α β) :=
    ((show Fixed F (fun x : Request F => (x.2.1.2.2.1,0)) by circuit).seq
      Branched.fixed_start).paid _ b
  have p := (Wire.Reader.clean_intake.pull x).mono (U:=pay α β) (fun a => by
    have y := a.first_cost α β
    unfold Narrow.X cabinet at y
    rw [Wire.Reader.intake_clean] at y
    exact y)
  exact (m.seq p).congr (fun i => Mini.scrub _)

theorem pay_book :
    Paid F (source (F:=F)) (fun a => a.liteBook) (pay α β) := by
  have b := budget α β
  have w : Paid F (source (F:=F)) (fun a => Digit.weights a.d.x a.d.t.array) (pay α β) := by
    apply Fixed.payTab (show Fixed F (fun x : Request F => x.1.pairs) by circuit) (.int 0)
      (show Fixed F (fun v : Request F × ℕ => v.1.1.2.2 v.2 - if v.1.2.2.1 v.2 then (4:ℤ) else 0)
        by circuit) _ b
    exact fun j => j.covers α β j.d.pN
  have r := (Mini.pay_shell (n (F:=F)) (fun a => a.X) (fun a => a.d.sound)).mono
    (U:=pay α β) (fun a => a.first_cost α β)
  have l := Paid.input (F:=F) (a:=source (F:=F)) (T:=pay α β)
  exact l.snd.fst.fst.fst.pair
    (l.snd.fst.snd.snd.snd.snd.pair (w.pair ((pay_start α β).seq r)))

theorem pay_census : Paid F (fun d : Sight F => (d.d.t.pairs,d.liteBook))
    (fun d => census d.d.t.pairs d.liteBook) (pay α β) := by
  have b := budget α β
  have k : Fixed F (fun x : (ℕ × Book F) × ℕ => Market.mark x.1.2 x.2) := by circuit
  have l := fun d : Sight F => d.covers α β d.d.pN
  let a := fun d : Sight F => (d.d.t.pairs,d.liteBook)
  exact (Gather.pay_steps Fixed.left k (show Fixed F
      (fun x : (ℕ × Book F) × ℕ => x.1.2.1 x.2) by circuit) a b l).pair
    (Gather.pay_steps Fixed.left k (show Fixed F
      (fun x : (ℕ × Book F) × ℕ => !(x.1.2.1 x.2)) by circuit) a b l)

theorem pay_reverse : Paid F
    (fun d : Sight F => ((d.d.t.pairs,d.liteBook),census d.d.t.pairs d.liteBook))
    (fun d => reverse d.d.t.pairs d.liteBook) (pay α β) := by
  let X := (ℕ × Book F) × Census
  apply pay_plant (.num 0) (show Fixed F (fun x : X => 2*x.1.1) by circuit) (.bit true)
    (show Fixed F (fun x : X × ℕ => linear x.1.1.2 x.2) by circuit)
    (show Fixed F (fun x : X × ℕ => localAt x.1.1.2 x.1.2 x.2) by circuit)
    _ (budget α β)
  intro d
  change (↑(2*d.d.t.pairs:ℕ):ℝ) ≤ _
  push_cast
  exact d.area α β (show 2 ≤ d.d.R₀ by rw [d.d.R_eq];omega) d.d.pN



end Sight
end NR15.Tier.Market
