import NR15.Flag.EntrySolution
import NR15.Flag.PaletteIndexPay

/-! Numerical preparation for a pale batch. No knowledge of the
ledger size is used outside the compact replay allowance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open scoped Classical
open Pale
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ} {δ : ℝ}


abbrev TailJob (F : Type) := ((Slip.Ticket F × ℕ) × Bundle.Block F) × Grid F
def orderOf (g : TailJob F) := Level.width (Fold.Panel.cabinet g.1.1.1.1)
def counter (g : TailJob F) := 3*g.1.1.1.2.2.1
def audit (g : TailJob F) := dark_test g.1.2 g.1.1.1.2.2 g.2
def claims (g : TailJob F) := paleArray g.1.1.1 (orderOf g) g.1.1.2 g.1.2 g.2
def settle (g : TailJob F) := Slip.plan (claims g)
def finish (g : TailJob F) := finalSlot g.1.1.1 g.1.1.2 g.1.2 g.2
def colors (g : TailJob F) :=
  swatch (g.1.1.1.1,g.1.1.1.2.1) (Batch.run (settle g)).1.1

structure Payment (δ : ℝ) (g : TailJob F) (r : ℕ) (t : ℝ) : Prop where
  compact : Script.Compact (audit g).1 r
  test : Script.bill δ r 1 1 (counter g) ≤ t
  usage : (Batch.tally (settle g):ℝ) ≤ t
  body : ((colors g).1.1.1:ℝ) ≤ t
  packet : (Bundle.count (colors g).2:ℝ) ≤ t

variable {g : ι → TailJob F} {r : ι → ℕ}
  (d : 0 < δ) (c : ∀ i, Payment δ (g i) (r i) (T i))

include d c

theorem funded (i : ι) : (counter (g i):ℝ) + (↑(1:ℕ):ℝ) + 1 ≤ T i :=
  (Script.billed d).trans (c i).test

theorem funds : Budget T := fun i => (funded d c i).trans' (le_add_of_nonneg_left (by positivity))

theorem paid_audit : Paid F g (audit ∘ g) T := by
  have t := funds d c
  have a := Fixed.var (F:=F) (X:=TailJob F)
  have b : Fixed F (fun x : TailJob F => Bundle.active x.1.2 true) := a.fst.snd.snd.fst.snd
  have q : Fixed F (counter (F:=F)) := by unfold counter; circuit
  have m : ∀ i, (counter (g i):ℝ) ≤ T i := fun i =>
    (funded d c i).trans' (by push_cast; linarith)
  have y := (q.paid g t).pair (q.payTab (Fixed.num 0) Fixed.var.snd g t m)
  exact (((Fixed.num 1).pair b.empty).paid g t).pair (y.pair (a.snd.paid g t))

theorem paid_claims : Paid F g (claims ∘ g) T := by
  have t := funds d c
  have u := (paid_audit d c).seq ((Script.pays (K:=fun _ => 1) (b:=audit ∘ g)
    d (fun i => (c i).compact) (fun _ => Script.unique_one _) (fun _ => le_rfl)).mono
    (fun i => (c i).test))
  have a := Fixed.var (F:=F) (X:=TailJob F)
  have f : Fixed F (fun g : TailJob F => g.1.1.2 + 2*orderOf g) := by circuit
  exact (a.fst.fst.fst.paid g t).pair (((a.fst.snd.fst.pair f).paid g t).pair
    (u.pair ((f.pair a.fst.snd.snd.snd).paid g t)))

end NR15.Flag.Ordered.Bottom
