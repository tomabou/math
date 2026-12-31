import NR53.PinQueueRunCost
import NR53.UncutResetWalk
import NR53.BalancePoint

/-! The compressed wake test and the balance search read only retained fields. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
open Front.Pile NR53.Phys.Uncut
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}

def stripped (v : View F) : View F := (v.1,v.2.1,stripLayer v.2.2)

theorem stripped_pin (v : View F) (i : ℕ) : pin (stripped v) i = pin v i := rfl
theorem stripped_pile (v : View F) (i : ℕ) :
    pile (stripped v) i = thinPile (pile v i) := strip_slice _ _

theorem test_thin (x y : Pile F) (j q : ℕ) :
    test (thinPile x,thinPile y,j) q = test (x,y,j) q := by
  simp only [test,strip_slice]
  rfl

theorem wake_thin (x y : Pile F) (j : ℕ) :
    wake (thinPile x,thinPile y,j) = wake (x,y,j) := by
  simp only [wake,test_thin]
  rfl

theorem stripped_wake (v : View F) (i : ℕ) :
    wake (query (stripped v) i) = wake (query v i) := by
  simp only [query,stripped_pin,stripped_pile]
  exact wake_thin ((pile v i).1,min (pile v i).2.1 v.1.2,(pile v i).2.2) _ _

theorem stripped_feed (v : View F) (t : PriorityTree.Index.Table) (i : ℕ) :
    feed (stripped v) t i = feed v t i := by
  simp only [feed,stripped_pin,stripped_wake,stripped_pile]
  rfl

theorem mark_thin (x : Pile F) (s : ℤ) (k : ℕ) :
    Balance.mark (thinPile x) s k = Balance.mark x s k := by
  simp only [Balance.mark,Balance.age,strip_slice]
  rfl

theorem probe_thin (x : Pile F) : Balance.probe (thinPile x) = Balance.probe x := by
  have l (s : ℤ) : Balance.index (thinPile x) s = Balance.index x s := by
    have h := funext (mark_thin x s)
    rw [Balance.index,h];rfl
  funext s
  simp only [Balance.probe,l,strip_slice]
  rfl

/-! The identifier heap, departure count and emitted note are invariant under projection. -/
theorem stripped_price (v : View F) (i : ℕ) :
    price (stripped v) i = price v i := by
  rw [price,stripped_pile,stripped_pin]
  rfl

theorem stripped_issue (v : View F) (j : ℕ) (m : Mem Bool) (x : PriorityTree.Item) :
    issue (stripped v) j m x = issue v j m x := by
  simp only [issue,ink,stamp,duration,stripped_price,stripped_pile,strip_slice]
  rfl

theorem stripped_transfer (v : View F) (x : Pair) :
    transfer (stripped v) x = transfer v x := by
  simp only [transfer,stripped_feed]
  rfl

theorem stripped_reroute (v : View F) (j : ℕ) (r : Row) (k : ℕ) :
    reroute (stripped v) j r k = reroute v j r k := by
  have h : transfer (stripped v) = transfer v := funext (stripped_transfer v)
  simp only [reroute,wave,h]
  rfl

theorem stripped_rows (v : View F) : rows (stripped v) = rows v := by
  simp only [rows,loadRows,stripped_feed]
  rfl

def short (c : Cursor F) : Cursor F := (stripped c.1,c.2)

theorem short_initial (z : Layer F) : initial (stripLayer z) = short (initial z) := by
  change (stripped (firstView z),rows (stripped (firstView z))) = _
  rw [stripped_rows]
  rfl

theorem short_down (c : Cursor F) (x : Desk) : downTo (short c) x = short (downTo c x) := by
  change (stripped (lower c.1 (key x.2.2.2)),reroute (stripped (lower c.1 (key x.2.2.2)))
    x.2.1 x.2.2.1 (count x)) = _
  rw [stripped_reroute]
  rfl

theorem short_across (c : Cursor F) (x : Desk) : across (short c) x = short (across c x) := rfl
theorem short_send (c : Cursor F) (x : Desk) : send (short c) x = send c x := stripped_issue _ _ _ _

/-! Projection leaves every recursive call, the returned book and the exact charged time unchanged. -/
section

theorem short_visit (e : ℕ) (c : Cursor F) (o : Book F) :
    visit e (short c) o = visit e c o := by
  induction e generalizing c o with
  | zero => rfl
  | succ e ih =>
    cases h : (look c).1 with
    | false =>
      rw [idle (show (look (short c)).1 = false from h),idle h]
      rfl
    | true =>
      rw [go (show (look (short c)).1 = true from h),go h]
      simp only [show look (short c) = look c from rfl,short_down,short_across,short_send,ih]
      rfl

theorem stripped_fast (z : Layer F) : fast (stripLayer z) = fast z := by
  rw [fast,short_initial,short_visit]
  rfl

open Branched
variable [DecidableEq F]

theorem opening_stripped (a : ι → Layer F) (g : ∀ i, Good (a i).1.1.1 (a i)) :
    Paid F (fun i => stripLayer (a i))
      (fun i => compact (a i).1.1.1 (Reduce.pack (a i).1.1.1 (Collect.extract (a i))))
      (fun i => readerFee (a i)) := by
  have t := paid_fast.pull (fun i => stripLayer (a i))
  simp only [stripped_fast,show ∀ z : Layer F, initFee (stripLayer z) = initFee z from fun _ => rfl] at t
  exact (t.mono (fun i => overall (g i))).congr (fun i => (faithful (g i)).1)

end

end NR53.Phys.Reader.Collect.Splitter
