import NR15.Flag.PierCost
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
namespace Machine
open NR15.Flag.Ordered.Bottom.Pass
open Parameters

theorem payment (m : Cover δ c k) :
    paid_reader ok pos c k (reader (F:=F)) := by
  intro I p d K s G v h
  let T := fun i => rate δ k (p i)
  have g : ∀ i, Fund c (p i) (T i) :=
    fun i => ⟨(v i).toSized,Parameters.extra (v i).toSized m⟩
  have b := DeskPay.budget g
  have x := Paid.input (F:=F) (a:=fun i => (data (p i) (d i) (K i),s i,G i)) (T:=T)
  have y := x.fst.seq (DeskPay.parse d K b p)
  have a := y.seq (DeskPay.pay_panel g v)
  have l := y.seq (DeskPay.pay_labels g v)
  have t := (y.snd.pair (a.pair x.snd.snd)).seq
    (paid_call (a:=d) (K:=fun i => Ordered.Pale.Slip.clear (mounted (d i) (K i)))
      (G:=G) b (fun i => (g i).funds (v i)))
  have w := x.snd.fst.snd
  have r : Paid F (fun i => (data (p i) (d i) (K i),s i,G i))
      (fun i => request (p i) (d i) (K i) (s i) (G i)) T :=
    (a.pair (w.fst.fst.pair w.fst.snd.fst)).pair
      ((l.pair t.snd).pair (t.fst.snd.fst.pair (t.fst.snd.snd.fst.pair w.snd.snd)))
  exact r.seq (Pier.paid (fun i => fits (v i) (g i) (h i) (G i)))

theorem complete (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
    (m : Cover δ c k) : Program (kit ok pos c k reader) δ c :=
  program m (read (ok:=ok) (pos:=pos)) (payment (ok:=ok) (pos:=pos) m)

end Machine
end NR15.Flag.Aux.Epoch
