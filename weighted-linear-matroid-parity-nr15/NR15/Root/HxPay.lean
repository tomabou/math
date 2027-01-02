import NR15.Root.HtPlan
import NR15.Root.HiTrigger

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

open NR15.Control (Plan)
open Glide (Trigger)
variable {σ μ : ℝ} {d : ℕ}

open NR15.Control (idle)
variable (U : I → Stage F) (V : I → Cell H)

def test (t : Stage F) (v : Cell H) :=
  decide (4096*h₀ t < (t.read (Glide.showAt v.body)).live.card)

theorem pay_test :
    Paid F (fun i => ((U i).rows,(V i).code)) (fun i => test (U i) (V i))
      (fun i => idle (U i)) := by
  let T i := idle (U i)
  let r i := (U i).rows
  have b : Budget T := fun i => Nat.one_le_cast.mpr (U i).bounds.2.1
  have y := Paid.input (F:=F) (a:=fun i => ((U i).rows,(V i).code)) (T:=T)
  have a := y.fst.seq (Ordinary.Route.SquareRoot.paid_sqrt F r b (fun _ => le_rfl))
  have x := y.snd.fst.snd.fst.snd.fst.snd.fst.fst.snd
  have z := (y.fst.pair x).seq (Rescan.pay_card r
    (fun i => (V i).body.x.1.1.2) b (fun _ => le_rfl))
  have f : Fixed F (fun p : ℕ × ℕ => decide (4096*(p.1+1) < p.2)) := by circuit
  exact (a.pair z).thenFixed f b

theorem pay_entry (u : Stage F → Cell H)
    (e : ∀ t, (u t).body.t = t) (C : Plan)
    (h : Paid F Stage.input (fun t => (u t).code) C.up) :
    Paid F Stage.input (fun t => ((t.rows,(u t).code),1)) C.up := by
  have z : Paid F (Stage.input (F:=F)) Stage.rows C.up := by
    refine h.fst.snd.fst.snd.fst.fst.fst.fst.fst.congr ?_
    intro t
    exact congrArg Stage.rows (e t)
  exact (z.pair h).pair ((Fixed.num 1).paid _ C.room)

theorem pay_leave (d : 0 ≤ δ) (l : ℕ) (e : ∀ i, (V i).body.t = U i)
    (C : Plan) (v : ∀ i, Epoch.rate δ l (size (U i)) ≤ C.up (U i)) :
    Paid F (fun i => ((U i).rows,(V i).code))
      (fun i => bare (Glide.showAt (V i).body)) (fun i => C.up (U i)) := by
  have b := Paid.input (F:=F) (a:=fun i => ((U i).rows,(V i).code)) (T:=fun i => C.up (U i))
  have h := Glide.pay_display (l:=l) (fun i => (V i).body) d
  exact b.snd.fst.seq (h.snd.mono (fun i => by rw [e i];exact v i))
end NR15.Root.High
