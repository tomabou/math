import NR15.Flag.MachineLane
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace DeskPay
open Parameters
open Ordered.Pale
variable {I : Type} {T : I → ℝ} {P : I → Size} {D E : I → Market.Desk F}
    {G H : I → Grid F} {L : I → Labels}
    (g : ∀ i, Fund c (P i) (T i))
    (v : ∀ i, Point c (P i) (D i) (G i))
variable {A : ∀ i, Change (D i) (E i)} {U : ∀ i, Archive ok pos c (P i) (D i)}
    (Y : ∀ i, Prune (U i) (A i) (H i)) (fee : ∀ i, (U i).cost (A i) ≤ T i)
include g Y

theorem lifted :
    Paid F (fun i => survey (A i) (U i)) (fun i =>
      Epoch.advance (P i) (A i) (H i) (U i).x.L) T := by
  let v := fun i => (Y i).w
  let s := fun i => (profiled _ (v i).table).sound
  let w := fun i => survey (A i) (U i)
  have b := budget g
  have q := (Fixed.var (F:=F)).paid w b
  have a := q.snd.snd
  have u := a.snd.fst
  have j := q.snd.fst.seq (pay_index g v)
  have n := j.fst.fst.snd.fst
  have k := (marks g Y).snd.fst
  have h := (n.pair q.fst.fst.fst).thenFixed
    (show Fixed F (fun x : ℕ × ℕ => Ridge.duration x.1 x.2) by circuit) b
  have t := (u.fst.pair h).thenFixed
    (show Fixed F (fun x : ℕ × ℕ => x.1+x.2) by circuit) b
  have l := (j.pair (u.fst.pair (k.pair u.snd.fst))).seq
    ((Flock.paid_clocked s).mono (fun i => (g i).levels (v i)))
  have z := k.pair (u.snd.snd.pair (a.fst.fst.pair (q.snd.fst.seq (pay_focus g v))))
  have step : Fixed F (fun x : (ℕ × Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ) × ℕ =>
    Ridge.rechoose x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) := by circuit
  exact t.pair (l.pair ((n.pair z).seq (Fixed.var.fst.payTab (.num 0) step _ b
    (fun i => (Nat.cast_le.mpr (v i).slots).trans (g i).slots))))

theorem previous :
    Paid F (fun i => survey (A i) (U i)) (fun i => Sparse.prior' (Y i).prior) T := by
  let v := fun i => (U i).x.v
  let w := fun i => survey (A i) (U i)
  have q := (Fixed.var (F:=F)).paid w (budget g)
  have z := (q.fst.seq (pay_index g v)).seq
    ((Flock.paid_lineage (fun i => (profiled _ (v i).table).sound)).mono
      (fun i => (g i).levels (v i)))
  exact (marks g Y).snd.pair (q.snd.snd.fst.fst.pair (z.pair q.snd.snd.snd.snd.fst.snd.snd.snd))

include fee
theorem destination :
    Paid F (fun i => survey (A i) (U i)) (fun i => (Y i).moved) T := by
  let w := fun i => survey (A i) (U i)
  have q := (Fixed.var (F:=F)).paid w (budget g)
  have b := previous g Y
  have m := q.snd.fst.seq (pay_index g (fun i => (Y i).w))
  have z := m.pair (b.fst.pair b.snd.snd.fst)
  refine (z.pair (pay_cargo g Y fee).fst).seq (Recycling.paid (budget g) ?_)
  intro i
  exact (Nat.cast_le.mpr ((Y i).g.work (U i).x.B.full (Y i).D.full (U i).D (Y i).keys)).trans
    (g i).copies

end DeskPay
end NR15.Flag.Aux.Epoch
