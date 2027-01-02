import NR15.Root.MdPopClock
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo.Pop
open NR53 NR53.Branched NR53.Phys
open NR15.Stairs NR15.Root.Solo.Relaunch NR15.Run
open NR15.Flag.Lookahead NR15.Flag.Tail
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {C : ℕ} {solver : NR53.Recovery.Book.Solver F}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {j i m ℓ : ℕ}

namespace March
abbrev Desk (F : Type) := March F × StopPoint F


def hold (x : Desk F) :=
  decide (x.1.first < x.2.1) && NR15.Flag.Lookahead.stop x.1.p x.1.factor x.1.threshold
    x.1.start x.2.2.2.2 x.2.2.2.1 x.1.observed

def deskAt (x : Desk F) := x.1.input x.2.1 (x.2.2.1,x.2.2.2.1)

def advance (u : StopPoint F × Bunch F × Mem Bool × Mem Bool) : StopPoint F :=
  (u.1.1+1,u.2.1,u.2.2.1,u.1.2.2.1)

theorem fixed_desk : Fixed F (fun x : Desk F => deskAt x) := by
  dsimp only [deskAt,input,n,p,r,start,book]
  circuit

theorem fixed_advance : Fixed F (fun x : StopPoint F × Bunch F × Mem Bool × Mem Bool =>
    advance x) := by
  unfold advance
  circuit

theorem paid_hold (x : ι → Desk F) (b : Budget T) (cp : ∀ i, ((x i).1.p:ℝ) ≤ T i) :
    Paid F x (fun i => hold (x i)) T := by
  let U := {z : Desk F × ℝ // 1 ≤ z.2 ∧ (z.1.1.p:ℝ) ≤ z.2}
  let j := fun i : U => i.val.1
  let t := fun i : U => i.val.2
  have bd : Budget t := fun i => i.property.1
  have q := Paid.input (F:=F) (a:=j) (T:=t)
  have r := q.fst.snd.snd.snd.snd.snd
  have p₁ := pay_stop bd q.fst.snd.snd.fst (fun i => i.property.2)
    r.snd.snd.snd.fst r.snd.snd.snd.snd r.fst q.snd.snd.snd.snd q.snd.snd.snd.fst r.snd.fst
  have g : Fixed F (fun a : (ℕ × ℕ) × Bool => decide (a.1.1 < a.1.2) && a.2) := by circuit
  have m := ((r.snd.snd.fst.pair q.snd.fst).pair p₁).thenFixed g bd
  exact m.pull (fun i => ⟨(x i,T i),b i,cp i⟩)

end March
end NR15.Root.Cargo.Pop
