import NR15.Flag.ShuttleKey
import NR15.Flag.ShuttlePush
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Lift

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby

open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Root.Carve NR15.Root.Slice
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n} {ρ : Fin n → Fin n}
  {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}
  {deck : Deck F} {E clocks : Mem ℕ} {m₁ : Chart.Marks F} {y : Bunch F}


open NR15.Flag.StaticCost NR15.Run
variable {ι : Type*} {T : ι → ℝ} {hs : ι → Pitch} {is js ns ps rs B : ι → ℕ}
  {ys : ι → Bunch F} {δ : ℝ} {d : ℕ}

abbrev GivenAt (F : Type) [Field F] [DecidableEq F] :=
  Pitch.Key × ℕ × ℕ × ℕ × ℕ × Bunch F

def readAt (x : GivenAt F) (t : ℕ) : Job F :=
  let h := Pitch.ofKey x.1
  let i := x.2.1
  let y := x.2.2.2.2.2
  (i,y.2.1,y.2.2,input x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 h.rows h.N h.H h.a h.b
    (h.width (i+1)) (h.width i) (h.N * (h.far i)) (h.N * (h.near i)) t y.1)

theorem fixed_readAt : Fixed F (fun x : GivenAt F × ℕ => readAt x.1 x.2) := by
  dsimp only [readAt,input,Pitch.b,Pitch.far,Pitch.near,Pitch.width,Pitch.ofKey]
  circuit

theorem paid_job (b : Budget T) (size : ∀ i, (is i:ℝ) ≤ T i)
    (hs : ι → Pitch) (ns ps rs : ι → ℕ) (ys : ι → Bunch F) :
    Paid F (fun i => ((hs i).key,is i,ns i,ps i,rs i,ys i))
      (fun i => job (hs i) (is i) (ns i) (ps i) (rs i) (ys i)) T := by
  let X := fun i => ((hs i).key,is i,ns i,ps i,rs i,ys i)
  have v := Paid.input (F:=F) (a:=X) (T:=T)
  have t := (v.fst.pair v.snd.fst).seq (Pitch.paid_height hs b size)
  exact (v.pair t).thenFixed fixed_readAt b

theorem paid_push
    (b : Budget T) (size : ∀ i, (is i:ℝ) ≤ T i) (dt : 0 < δ)
    (ready : ∀ i, Ready (job (hs i) (is i) (ns i) (ps i) (rs i) (ys i)).2.2.2)
    (wide : ∀ i, ns i ≤ (hs i).N)
    (bill : ∀ i, envelope δ (hs i).N (hs i).H ((hs i).width (is i+1)) (B i) 0 ≤ T i) :
    Paid F (fun i => ((hs i).key,is i,ns i,ps i,rs i,ys i))
      (fun i => run (job (hs i) (is i) (ns i) (ps i) (rs i) (ys i))) T :=
  (paid_job b size hs ns ps rs ys).seq ((paid_run _ dt ready wide B).mono bill)

end NR15.Stairs.Lift

