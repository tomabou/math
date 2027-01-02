import NR15.Root.MdFolioPurse
import NR15.Sparse.Front
import NR15.Root.MdSweepPay
import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo.Reopen
open NR53 NR53.Nested NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {t : ℝ} {x : Reopen F}

variable {j q : ℕ} {j₀ q₀ : ι → ℕ}

def lifted (x : Reopen F) := loadedRows x.wide x.total x.high x.low x.held x.chosen
def middle (x : Reopen F) := frontBoard x.file.desk

structure Service (x : Reopen F) (j q : ℕ) (δ t : ℝ) : Prop extends Prologue x δ t where
  ready : Returning.Ready x.total x.high x.low x.cutoff x.side j x.call
  amount : Returning.Bill δ x.total x.high x.side j ≤ t
  panel : NR15.Shuttle.Panel x.file.desk x.wide (x.high*x.high) j
  forward : ((x.wide+1:ℕ):ℝ)*(x.high*x.high:ℕ)*((j:ℝ)+1) ≤ t
  full : x.held.1.width = x.wide
  order : ∃ ν, Tidy.Order x.wide x.total x.high x.low x.side q x.held.1.old x.held.2.1
    x.held.2.2 x.held.1.board.2.1 ν x.chosen
  first : Slice.price δ x.total x.high x.side ≤ t
  second : Tidy.bill δ x.total x.high x.side q ≤ t
  heldRoom : Match.Room x.wide (NR15.Compact.Size x.held.1.board.2.1 x.wide) t
  stepRoom : Match.Room (Ledger.span x.wide)
    (NR15.Compact.Size x.middle.2.1 (Ledger.span x.wide)) t

theorem Service.ticket (v : Service x j q δ t) :
    Shell.Qualified x.wide x.total x.high x.low (x.cutoff+1) x.side x.held.1.old x.held.2.1
      x.held.2.2 x.held.1.board.2.1 := by
  rw [← v.full]
  exact v.lower

variable (a : ι → Reopen F) (d : 0 < δ)
  (u : ∀ i, Service (a i) (j₀ i) (q₀ i) δ (T i))
include d u

theorem paid_entry : Paid F a (fun i => (a i).call) T := by
  have z := fun i => (u i).toPrologue
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have f := paid_brief a d z
  exact p.fst.snd.pair ((paid_file a z).pair (p.snd.fst.snd.snd.pair
    (f.fst.pair (f.snd.fst.fst.snd.fst.pair (paid_trials a d z).fst))))

theorem paid_return : Paid F a (fun i => Returning.close (a i).call) T :=
  (paid_entry a d u).seq ((Returning.paid d _ (fun i => (u i).ready)).mono
    (fun i => (u i).amount))

omit d in
theorem paid_middle : Paid F a (fun i => (a i).middle) T :=
  (paid_file a (fun i => (u i).toPrologue)).fst.snd.seq
    ((NR15.Shuttle.paid_front' _ (fun i => (u i).panel)).mono (fun i => (u i).forward))

theorem paid_lifted : Paid F a (fun i => (a i).lifted) T := by
  have b : Budget T := fun i => (u i).budget
  choose ν v using fun i => (u i).order
  have f : Fixed F (fun x : Reopen F => (onlyTicket x.wide x.total x.high x.low x.side
      x.held.1.old x.held.2.1 x.held.2.2 x.held.1.board.2.1 x.held.1.board.2.2,
      x.chosen,true)) := by
    unfold onlyTicket
    circuit
  exact (f.paid a b).seq ((Tidy.paid_sweep d v _ _).mono (fun i => (u i).second))

theorem paid_board : Paid F a (fun i => (a i).board) T := by
  have b : Budget T := fun i => (u i).budget
  choose ν v using fun i => (u i).order
  have f : Fixed F (fun x : Reopen F × Grid F =>
      (onlyTicket x.1.wide x.1.total x.1.high (x.1.cutoff+1) x.1.side x.1.held.1.old
        x.1.held.2.1 x.1.held.2.2 x.1.held.1.board.2.1 x.2,x.1.low,x.1.chosen)) := by
    unfold onlyTicket
    circuit
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have g := (p.pair (paid_lifted a d u)).thenFixed f b
  have cut : Paid F a (fun i => (a i).live.1.cut) T := p.snd.fst.fst.fst.snd.snd
  exact (g.pair ((paid_middle a u).pair cut)).seq
    (Court.paid_leading d (fun i => (u i).ticket) v _ _ _ b (fun i => (u i).first)
      (fun i => (u i).second) (fun i => (u i).heldRoom) (fun i => (u i).stepRoom))

end NR15.Root.Cargo.Reopen
