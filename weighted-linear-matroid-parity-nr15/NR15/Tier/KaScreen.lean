import NR15.Tier.FeSetup
import NR15.Tier.JeLaunch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}
variable {u : Supply F} {live : Mem Bool} {n : ℕ}


/-- Enumerate black axes once. All later loops computing the root matrix
use these dense indices and expand rows only through stored addresses. -/
abbrev Stock (F : Type) := (Supply F × Mem Bool) × Rack F × Ids

def stock (u : Supply F) (live : Mem Bool) : Stock F :=
  ((u,live),run u u.1.2.1,enumerate u.2.1 u.1.1)

namespace Stock
variable (b : Stock F)
def num := b.1.1.1.1
def nodes := b.1.1.1.2.1
def volume := b.2.2.1+b.nodes+1
def owner := b.2.1.1
def fee := b.2.1.2.1
def info (i : ℕ) : Packing.Info := (b.owner i,b.1.2 i,b.1.1.2.1 i)
def header : Packing.Header :=
  ((b.num,b.num),tab (0,false,false) b.num b.info)
def board := Packing.board b.header
def cell (i j : ℕ) :=
  if b.1.2 i && decide (b.owner i = b.owner j) then 0
  else if b.fee i+b.fee j = 0 then b.1.1.2.2.2.2 i j else 0
def grid := rectangle b.2.2.1 b.num fun i j => b.cell (b.2.2.2 i) j
def table := tab (fun _ => (0:F)) b.num fun i => b.grid (Packing.back b.2.2 i)
def register : Packing.Register F := ((b.volume,b.num),b.fee,b.2.1.2.2)
def launch : Packing.Launch F := (b.nodes,b.table,b.board,b.register)

theorem board_read (i : Fin b.num) :
    b.board.owner i.val = b.owner i.val ∧
      b.board.live i.val = b.1.2 i.val ∧ b.board.row i.val = b.1.1.2.1 i.val := by
  change (b.header.2 i.val).1 = _ ∧ (b.header.2 i.val).2.1 = _ ∧ (b.header.2 i.val).2.2 = _
  simp only [header,tab_in _ _ i.isLt]
  exact ⟨rfl,rfl,rfl⟩

section
variable (s : J → Stock F)
    (d : Budget U) (r : ∀ i, ((s i).num:ℝ) ≤ U i)
    (m : ∀ i, ((s i).2.2.1:ℝ) ≤ U i)
    (q : ∀ i, ((s i).2.2.1:ℝ)*(s i).num ≤ U i)
include r m q d

theorem paid_launch : Paid F s (fun i => (s i).launch) U := by
  have a := Fixed.var (F:=F) (X:=Stock F)
  have n := a.fst.fst.fst.fst
  have t := a.fst.fst.fst.snd.fst
  have y : Paid F s (fun i => (s i).board) U := by
    have k := n.payTab ((Fixed.num 0).pair ((Fixed.bit false).pair (.bit false)))
      (show Fixed F (fun x : Stock F × ℕ => x.1.info x.2) by wireStep) s d r
    exact (((n.pair n).paid s d).pair k).seq (Packing.pay_board _ d r)
  have h := a.snd.snd.fst.payRect n
    (show Fixed F (fun x : (Stock F × ℕ) × ℕ => x.1.1.cell (x.1.1.2.2.2 x.1.2) x.2)
      by wireStep) s d (fun i => ⟨m i,r i,q i⟩)
  have k := Packing.pay_back (a.snd.snd.paid s d) d m
  have w := Fixed.var (F:=F) (X:=ℕ × Grid F × Mem ℕ)
  have v := Fixed.var (F:=F) (X:=(ℕ × Grid F × Mem ℕ) × ℕ)
  have g : Paid F s (fun i => (s i).table) U :=
    ((n.paid s d).pair (h.pair k)).seq
      (w.fst.payTab (Fixed.lit 0).empty (v.fst.snd.fst.get (v.fst.snd.snd.get v.snd)) _ d r)
  have p : Fixed F (fun b : Stock F => b.register) := by wireStep
  exact (t.paid s d).pair (g.pair (y.pair (p.paid s d)))

end
end Stock

theorem paid_stock (x : J → Supply F × Mem Bool) (b : Budget U)
    (d : ∀ i, ((x i).1.1.1:ℝ) ≤ U i)
    (q : ∀ i, ((x i).1.1.2.1:ℝ)*((x i).1.1.1+1:ℝ) ≤ U i) :
    Paid F x (fun i => stock (x i).1 (x i).2) U := by
  have z := Fixed.var (F:=F) (X:=Supply F × Mem Bool)
  have v := Fixed.var (F:=F) (X:=(Supply F × Mem Bool) × ℕ)
  have h := z.fst.fst.fst.enumerate (v.fst.fst.snd.fst.get v.snd) x b d
  exact Paid.input.pair ((Paid.input.fst.seq (paid_run _ b d q)).pair h)

end NR53.Recovery.Mid.Fir
