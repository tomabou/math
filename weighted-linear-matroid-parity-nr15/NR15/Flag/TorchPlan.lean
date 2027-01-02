import NR15.Flag.TorchHeavy
import NR15.Flag.TorchPay
import NR15.Flag.TorchSum
import NR15.Flag.PaleSortCost
/-! The chronological plan from the cleared directory.
Both pages carry a single, shared sorted pair schedule. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave


abbrev Request (F : Type) := Fold.Panel F × ℕ
def tray (v : Request F) := (Fold.Panel.cabinet v.1,Fold.Panel.lists v.1 v.2)
def ticket (v : Request F) : Slip.Ticket F := (v.1,v.2,Pale.result (tray v))
def pages (v : Request F) : Page F × Page F :=
  let t := ticket v
  let u := page (t,false)
  (u,((t,true),u.2))

def dummy (M : Fold.Panel F) : Page F × Page F :=
  let t : Slip.Ticket F := (M,0,(0,fun _ => 0))
  let u : Page F := ((t,false),fun _ => false)
  (u,u)
def number (M : Fold.Panel F) := (Fold.Panel.directory M).1.1
def catalog (M : Fold.Panel F) := table number dummy pages M
def amount (n : ℕ) := (n+2)*(logFactor n+1)
def fee (v : Request F) := amount (Fold.fringe (tray v).2).1
def planFee (M : Fold.Panel F) := ∑ i ∈ range (number M), (fee (M,i)+1)
def clock (M : Fold.Panel F) := (Fold.Panel.cabinet M,(Fold.Panel.directory M).1)
def prepare (x : Cabinet F) (M : Fold.Panel F) : Plan F :=
  (clock M,queue x,catalog M)

theorem quick_pages : Quick F fee (pages (F:=F)) := by
  have b := Quick.unit (fee (F:=F))
  have m (v : Request F) : Merge.price (Fold.fringe (tray v).2).1 ≤ (fee v:ℝ)+1 := by
    unfold Merge.price fee amount
    push_cast
    exact le_add_of_nonneg_right zero_le_one
  have h := (show Fixed F (tray (F:=F)) by circuit).paid id b
  have p : Paid F id ticket (fun i : Request F => (fee i:ℝ)+1) :=
    Paid.input.fst.pair (Paid.input.snd.pair (h.seq (Layout.paid.mono m)))
  have v := (p.pair ((Fixed.bit false).paid id b)).seq
    (paid_page b (fun i => (Merge.base _).trans (m i)))
  exact v.pair ((p.pair ((Fixed.bit true).paid id b)).pair v.snd)

theorem paid_catalog {M : ι → Fold.Panel F} (b : Budget T)
    (v : ∀ i, ((planFee (M i)):ℝ) ≤ T i) :
    Paid F M (catalog ∘ M) T :=
  paid_table (show Fixed F (number (F:=F)) by circuit)
    (show Fixed F (dummy (F:=F)) by unfold dummy; circuit) quick_pages b v

theorem paid_prepare {M : ι → Fold.Panel F} {x : ι → Cabinet F} {n : ι → ℕ}
    (p : ∀ i, Level.Sound (n i) (x i)) (e : ∀ i, clock (M i) = Fold.book (x i))
    (b : Budget T) (v : ∀ i, ((planFee (M i)):ℝ) ≤ T i)
    (u : ∀ i, Level.rate (x i) ≤ T i) :
    Paid F M (fun i => prepare (x i) (M i)) T := by
  have w := (show Fixed F (clock (F:=F)) by circuit).paid M b
  exact w.pair (((w.congr e).seq (((pay_time p).seq (pay_queue p)).mono u)).pair
    (paid_catalog b v))

end NR15.Flag.Aux.Torch
