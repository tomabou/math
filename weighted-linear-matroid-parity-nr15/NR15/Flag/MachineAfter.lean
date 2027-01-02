import NR15.Flag.MachineMove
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
include g Y fee

theorem pay_locations :
    Paid F (fun i => survey (A i) (U i)) (fun i => (Y i).locations) T := by
  have q := (Fixed.var (F:=F)).paid (fun i => survey (A i) (U i)) (budget g)
  have l := q.fst.fst.fst.pair (q.snd.snd.fst.fst.pair (lanes g Y fee))
  exact l.seq (Dock.paid_active (budget g) (fun i =>
    (Nat.cast_le.mpr (Y i).sizes.1).trans (g i).width))

variable {R : I → Table F} {V : ∀ i, Archive ok pos c (P i) (E i)}
    (z : ∀ i, (Y i).added (R i) (V i))
    (rate : ∀ i, Prune.price (u:=U i) (a:=A i) (V i) ≤ T i)

theorem pay_entry (R : I → Table F) :
    Paid F (fun i => (survey (A i) (U i),R i))
      (fun i => entry (Y i).next (Y i).prior (U i).Z.1.2.1 (Y i).moved (Y i).locations (R i)) T := by
  let w := fun i => (survey (A i) (U i),R i)
  have q := (Fixed.var (F:=F)).paid w (budget g)
  have h := q.fst
  exact (h.snd.fst.pair (h.seq (lifted g Y))).pair ((h.seq (previous g Y)).pair
    (h.snd.snd.snd.snd.fst.snd.fst.pair ((h.seq (destination g Y fee)).pair
      ((h.seq (pay_locations g Y fee)).pair q.snd))))

include z rate in
theorem pay_new :
    Paid F (fun i => (survey (A i) (U i),R i))
      (fun i => (V i).out) T := by
  have h := pay_entry g Y fee R
  have q := h.seq (pay_forward g (fun i => (Y i).next) ok pos
    (fun i => (Y i).layout_next))
  have r := q.seq (((Sweep.paid_fly false (Sweep.paid_advance J pos)).paid
    (fun i => (z i).2.2.2)).mono rate)
  exact (h.fst.snd.congr (fun i => (z i).2.1.symm)).pair r

end DeskPay
end NR15.Flag.Aux.Epoch
