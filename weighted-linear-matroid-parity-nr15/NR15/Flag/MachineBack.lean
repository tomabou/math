import NR15.Flag.MachineInitial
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

def survey (a : Change d e) (u : Archive ok pos c p d) :=
  (rawIn p d,rawIn p e,a.log,u.out)

include g Y

theorem marks :
    Paid F (fun i => survey (A i) (U i)) (fun i =>
      (Ridge.erase (world (D i)) (world (E i)) (A i).log,
        Ridge.create (world (D i)) (world (E i)) (A i).log)) T := by
  let v := fun i => (U i).x.v
  let w := fun i => (Y i).w
  have h := (Fixed.var (F:=F)).paid (fun i => survey (A i) (U i)) (budget g)
  have t := (h.fst.seq (pay_index g v)).pair
    ((h.snd.fst.seq (pay_index g w)).pair h.snd.snd.fst)
  exact t.seq (pay_borders (budget g)
    (fun i => Nat.mul_pos (by decide : 0 < 7) (g i).positive)
    (fun i => (g i).meter) (fun i => (v i).slots) (fun i => (w i).slots))

theorem back :
    Paid F (fun i => survey (A i) (U i)) (fun i => Sparse.depart ((U i).backward (A i))) T := by
  let X := fun i => (U i).x
  let B := fun i => survey (A i) (U i)
  let b := budget g
  have h := (Fixed.var (F:=F)).paid B b
  have f := h.snd.snd.snd
  have a := (h.fst.pair f.fst).seq (pay_control g X ok pos)
  have j := h.fst.seq (span g X ok pos)
  have w := (Fixed.num (F:=F) 0).empty.paid B b
  have l := (marks g Y).fst.pair (w.pair (w.pair f.snd.fst.snd.snd.snd))
  exact (((a.pair l).pair j).pair f.snd).pair j

include fee
theorem pay_cargo :
    Paid F (fun i => survey (A i) (U i)) (fun i => (Y i).Y) T :=
  ((back g Y).seq (((Sweep.paid_fly true (Sweep.paid_undo (F:=F) pos)).paid
    (fun i => (Y i).swept)).mono fee)).snd

end DeskPay
end NR15.Flag.Aux.Epoch
