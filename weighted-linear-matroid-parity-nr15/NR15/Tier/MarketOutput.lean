import NR15.Tier.MarketActions
/-! Assemble all paid parts of the root interface. -/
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

abbrev issued (d : Desk F) := Atlas.output (d.atlas α β)
abbrev Side (F : Type) := Probes F × Mem (Grid F)

def pointAt (x : (Side F × ℕ) × ℕ) :=
  let z := x.1.1
  let i := x.1.2
  let k := Atlas.src z.1.1 x.2
  let e := z.1.1.1
  if Vault.role e k = 2 then z.2 (boss (Vault.b e) k) i (Vault.off e k - 1)
  else if Vault.role e k = 1 then z.1.2 i (boss (Vault.b e) k)
  else z.1.2 i k

include h

theorem pay_grid : Paced F (probes α β) (fun d => Atlas.grid (d.atlas α β))
    (pay α β) (fun d => d.lag α) := by
  have b := budget α β h
  have e := Paced.input.pair (pay_all α β h)
  apply e.thenPaid
  apply Fixed.payRect (show Fixed F (fun z : Side F => Atlas.m z.1.1) by circuit)
    (show Fixed F (fun z : Side F => Atlas.n z.1.1) by circuit)
    (show Fixed F (pointAt (F:=F)) by circuit) _ b
  intro d
  have c := (d.small α β).trans d.nN
  exact ⟨d.covers α β h ((d.bR α β).trans d.rN),d.covers α β h c,
    d.area α β h (d.bR α β) c⟩

theorem pay_roots : Paid F (maps α β) (fun d => Atlas.roots (d.atlas α β)) (pay α β) :=
  pay_plant (.num 0) (show Fixed F (Atlas.width (F:=F)) by circuit)
    (show Fixed F (fun z : Atlas F × ℕ => decide (Vault.role z.1.1 z.2 = 1)) by circuit)
    (show Fixed F (fun z : Atlas F × ℕ => boss (Vault.b z.1.1) z.2) by circuit)
    (show Fixed F (fun z : Atlas F × ℕ => Tape.loc z.1.2 z.2) by circuit)
    _ (budget α β h) (fun d => d.covers α β h d.nN)

theorem pay_meta : Paid F (maps α β) (fun d => Atlas.metadata (d.atlas α β)) (pay α β) := by
  have b := budget α β h
  have l := fun d : Desk F => d.covers α β h ((d.small α β).trans d.nN)
  have n : Fixed F (Atlas.n (F:=F)) := by circuit
  have y := n.payTab (.num 0) (show Fixed F
    (fun z : Atlas F × ℕ => Vault.role z.1.1 (Atlas.src z.1 z.2)) by circuit) (maps α β) b l
  have z := n.payTab (.num 0) (show Fixed F
    (fun q : Atlas F × ℕ => Vault.grade q.1.1 (Atlas.src q.1 q.2)) by circuit) (maps α β) b l
  have m := Paid.input.pair (pay_roots α β h)
  let a := fun d : Desk F => (d.atlas α β,Atlas.roots (d.atlas α β))
  have t := Fixed.payTab (Fixed.left.seq n) (.num 0)
    (show Fixed F (fun q : (Atlas F × Mem ℕ) × ℕ =>
      Atlas.address q.1.1 q.1.2 q.2) by circuit) a b l
  exact y.pair ((m.seq t).pair z)

theorem pay_output :
    Paced F (maps α β) (issued α β) (pay α β) (fun d => d.lag α) := by
  have b := budget α β h
  have c := (show Fixed F (fun z : Atlas F => (Atlas.n z,Atlas.m z)) by circuit).paid (maps α β) b
  have g := ((Paid.input.pair (pay_left α β h)).paced (fun d => d.lag α)).seq (pay_grid α β h)
  exact (c.paced _).pair (g.pair ((pay_meta α β h).paced _))

theorem pay_both :
    Paced F (Desk.request (F:=F)) (fun d => (d.atlas α β,d.issued α β))
      (pay α β) (fun d => d.lag α) :=
  (pay_atlas α β h).seq (Paced.input.pair (pay_output α β h))

end Desk
end NR15.Tier.Market
