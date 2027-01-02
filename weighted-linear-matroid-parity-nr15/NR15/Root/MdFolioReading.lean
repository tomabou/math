import NR15.Root.MdFolioRates
import NR15.Root.MdDecide
import NR53.WideLabBoardBound
import NR53.WideLabInvocationLow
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

variable {j q len : ℕ} {j₀ q₀ len₀ : ι → ℕ}

def picked (x : Reopen F) := (enumerate x.chosen x.wide).1
def count (x : Reopen F) := (enumerate x.tags (Ledger.span x.wide)).1
def feeFor (x : Reopen F) (δ : ℝ) (l : ℕ) := Thin.Ready.Price δ x.total x.high x.low x.side l
def visibleAt (x : Reopen F) (u : Scroller F) (l : ℕ) :=
  Thin.Ready x.wide x.total x.high x.low x.side l u.1.old u.2.1 u.2.2 u.1.board.2.1 x.chosen
def ask (x : Reopen F) : Flip.Request F := (x.board,x.tags)
def pairCall (x : Reopen F) : Duo F :=
  (x.plan.1,x.file.notice.choices,x.firstCall,x.secondCall)

structure Readings (x : Reopen F) (j q len : ℕ) (δ t : ℝ) : Prop extends Service x j q δ t where
  span : x.file.desk.width = x.wide
  room : Match.Room (Ledger.span x.wide) x.count t
  lowerVisible : x.visibleAt x.held x.picked
  cold : x.visibleAt x.held x.count
  hot : x.visibleAt x.live x.count
  coldFee : x.feeFor δ x.picked ≤ t
  wideFee : x.feeFor δ x.count ≤ t
  counted : Rank.Funded x.pairCall (4096*x.total) (64*x.high) (8*x.side) len
  rank : Rank.price δ (4096*x.total) (64*x.high) (8*x.side) len ≤ t

variable (a : ι → Reopen F) (d : 0 < δ)
    (u : ∀ i, Readings (a i) (j₀ i) (q₀ i) (len₀ i) δ (T i))
include d u

omit d in
theorem width (i : ι) : (Ledger.span (a i).file.desk.width : ℝ) ≤ T i := by
  rw [(u i).span]
  exact (u i).room.1

theorem paid_order : Paid F a (fun i => (a i).ask) T := by
  have b : Budget T := fun i => (u i).budget
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have h := (paid_file a (fun i => (u i).toPrologue)).fst.snd
  exact ((h.pair (paid_board a d (fun i => (u i).toService))).pair p.snd.snd.snd).seq
    (Ledger.paid_order _ b (width a u))

theorem paid_qBelow : Paid F a (fun i => (a i).qBelow) T := by
  have b : Budget T := fun i => (u i).budget
  have f : Fixed F (fun x : Reopen F × Grid F =>
      (onlyTicket x.1.wide x.1.total x.1.high x.1.low x.1.side x.1.held.1.old
        x.1.held.2.1 x.1.held.2.2 x.1.held.1.board.2.1 x.2,x.1.chosen)) := by
    unfold onlyTicket
    circuit
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have g := (p.pair (paid_lifted a d (fun i => (u i).toService))).thenFixed f b
  exact g.seq ((Thin.paid_gathered δ (fun i => (u i).lowerVisible) _).mono
    (fun i => (u i).coldFee))

def smallTicket (x : Reopen F) (u : Scroller F) :=
  (onlyTicket x.wide x.total x.high x.low x.side u.1.old u.2.1 u.2.2 u.1.board.2.1
    (fun _ _ => 0)).1

theorem paid_qAbove : Paid F a (fun i => (a i).qAbove) T := by
  have b : Budget T := fun i => (u i).budget
  have f : Fixed F (fun x : Reopen F × Flip.Request F =>
      (x.1.smallTicket x.1.held,x.1.smallTicket x.1.live,x.1.chosen,x.2.2,x.2.1)) := by
    unfold smallTicket onlyTicket
    circuit
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have g := (p.pair (paid_order a d u)).thenFixed f b
  exact g.seq (Court.paid_complete δ _ _ b (fun i => (u i).room)
    (fun i => (u i).cold) (fun i => (u i).hot) (fun i => (u i).wideFee) (fun i => (u i).wideFee))

theorem paid_pair : Paid F a (fun i => (a i).pairCall) T := by
  have b : Budget T := fun i => (u i).budget
  have n₁ : Fixed F (fun x : Reopen F => x.wide) := by circuit
  have p := paid_brief a d (fun i => (u i).toPrologue)
  have ids := n₁.payTab (.num 0) Fixed.right a b (fun i => (u i).width)
  have w : Paid F a (fun i => (a i).file.desk.log.route) T :=
    (paid_file a (fun i => (u i).toPrologue)).thenFixed
      (show Fixed F (fun x : Folio F => x.desk.log.route) by circuit) b
  have idx := w.seq (paid_recovery _ b (width a u))
  have s := ((show Fixed F (fun x : Reopen F => Ledger.span x.wide) by circuit).paid a b)
  have first : Paid F a (fun i => (a i).firstCall) T :=
    (s.pair (idx.pair w.snd.fst)).pair ((paid_order a d u).snd.pair
      ((paid_qAbove a d u).pair (paid_return a d (fun i => (u i).toService))))
  have second : Paid F a (fun i => (a i).secondCall) T :=
    ((n₁.paid a b).pair (ids.pair ids)).pair (Paid.input.snd.snd.snd.pair
      ((paid_qBelow a d u).pair (paid_trials a d (fun i => (u i).toPrologue)).snd))
  exact p.snd.fst.fst.pair (p.snd.snd.pair (first.pair second))

theorem paid_answer : Paid F a (fun i => (a i).answer) T := by
  have r := (Paid.input (F:=F) (a:=a) (T:=T)).fst.snd.snd
  have b : Budget T := fun i => (u i).budget
  have scalers : Fixed F (fun x : Reopen F => (64*x.high,8*x.side)) := by circuit
  exact ((paid_pair a d u).pair (scalers.paid a b)).seq
    ((Rank.counted d _ (fun i => (u i).counted)).mono (fun i => (u i).rank))

end NR15.Root.Cargo.Reopen
