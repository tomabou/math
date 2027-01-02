import NR15.Flag.ShuttleJob
import NR15.Flag.ShuttleDown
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

abbrev Target (F : Type) [Field F] [DecidableEq F] :=
  Pitch.Key × ℕ × ℕ × ℕ × ℕ × Bunch F × ℕ

def select (u : (Target F × ℕ) × Bunch F) : GivenAt F :=
  let a := u.1.1
  (a.1,a.2.1-(u.1.2+1),a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,u.2)

theorem fixed_select : Fixed F (select (F:=F)) := by
  unfold select
  circuit

set_option maxHeartbeats 1800000 in
theorem paid_down
    (b : Budget T) (size : ∀ i, (is i:ℝ) ≤ T i) (dt : 0 < δ)
    (ready : ∀ i, Prepared (hs i) (is i) (ns i) (ps i) (rs i) (ys i) (js i))
    (wide : ∀ i, ns i ≤ (hs i).N)
    (count : ∀ i, js i ≤ d+1)
    (bill : ∀ i l, l < js i →
      envelope δ (hs i).N (hs i).H ((hs i).width (is i-(l+1)+1)) (B i) 0 ≤ T i) :
    Paid F (fun i => ((hs i).key,is i,ns i,ps i,rs i,ys i,js i))
      (fun i => down (hs i) (is i) (ns i) (ps i) (rs i) (ys i) (js i)) T := by
  let X := fun i => ((hs i).key,is i,ns i,ps i,rs i,ys i,js i)
  let s := fun i => down (hs i) (is i) (ns i) (ps i) (rs i) (ys i)
  have v := (Paid.input (F:=F) (a:=X) (T:=T)).snd.snd.snd.snd.snd
  refine Paid.loop (n:=js) (s:=s) b b (d+1) ?_ v.snd v.fst ?_
  · exact fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count i))
      ((by norm_num : (0:ℝ) ≤ 1).trans (b i))
  let k := fun z : NR53.Tick js => is z.1 - (z.2.val+1)
  have z : Budget (fun z : NR53.Tick js => T z.1) := fun z => b z.1
  have j : ∀ l : NR53.Tick js, (k l:ℝ) ≤ T l.1 :=
    fun l => (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (size _)
  have q := paid_push (hs:=fun l : NR53.Tick js => hs l.1)
    (ns:=fun l => ns l.1) (ps:=fun l => ps l.1) (rs:=fun l => rs l.1)
    (ys:=fun l => s l.1 l.2.val) (B:=fun l => B l.1)
    z j dt (fun l => ready _ _ l.2.isLt) (fun l => wide l.1) (fun l => bill _ _ l.2.isLt)
  exact (fixed_select.paid _ z).seq q

end NR15.Stairs.Lift

