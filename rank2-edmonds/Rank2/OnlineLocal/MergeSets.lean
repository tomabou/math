import Rank2.OnlineLocal.DeltaTests
import Rank2.Internal.BillSet
import Rank2.Online.Initial

/-! Merges on the ticket desk. Destructive writes in the old
script are independent sparse updates. No finite set union, subtraction
or conversion to a sorted list is a constant-time primitive. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Invoice
open Online Local.Round.Book Large
variable {I : Type} [Fintype I] [DecidableEq I] [Address I] {W : Wire}

omit [Address I] in
theorem paid (W : Wire) (l : List I) :
    EC.Pays (paint (W:=W) l) l.length := by
  induction l with
  | nil => intro K _ _ h x;exact Nat.zero_le _
  | cons i l ih =>
    intro K _ _ h x;have := ih K h x
    simp only [paint,List.length_cons,Code.run,Run.bind,Run.step]
    omega

omit [Address I] in
theorem covers (W : Wire) (l : List I) :
    EC.Pays (paint (W:=W) l) (Fintype.card I) := by
  induction l with
  | nil => rw [paint]; exact EC.Pays.tab _
  | cons i l ih =>
    intro K _ _ h x
    have := ih K h x
    simp only [paint,Code.run,Run.bind,Run.step]
    omega

def fill [Listing I] (W : Wire) (h : Listing.fee I ≤ 3) :
    (l : List I) → EC (paint (W:=W) l) 32 4
  | [] => (EC.tab (fun _ => EC.flag false (by decide)) (by omega)).pad (by omega)
  | i::l => (EC.write (fill W h l) (.addr i) (.flag true)).pad

def maskAt [Listing I] (W : Wire) (h : Listing.fee I ≤ 3) (s : Bag I) :
    EC (mask (W:=W) s.view) (price (Address.span I)+48) (price (Address.span I)+21) := by
  let r := s.list
  have hs : Survey r r.val.length (price (Address.span I)+15) := by
    apply Survey.byCount s.list_cost
    have hl : r.val.length = s.count := by rw [show r.val = _ from s.list_val,length_ordered,s.card]
    rw [hl,Nat.mul_succ,Nat.add_mul]
    have := price_pos (Address.span I)
    omega
  -- The blank tabulation covers even an eagerly built index dictionary.
  let q := (EC.fund r hs (fill W h r.val) (paid W r.val)).indices (Fintype.card I)
    (fun t x => covers W r.val _ t x)
  exact (q.mono (by omega) (by omega)).relabel
    (by rw [show r.val = _ from s.list_val];rfl)

def compareAt (erase : Bool) (i : I) : EC (combine erase i) 32 1 := by
  unfold combine
  cases erase <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> emit_ec

def fee (I : Type) [Address I] := price (Address.span I)+48

def scan [Numbered I] [InOrder I] (erase : Bool) :
    EF' (sweep (combine erase) (ordered (Finset.univ : Finset I))) Bag.view (fee I) 1 := by
  let z := (Numbered.code (I:=I)).symm
  refine (spanLoop z (P:=fun l => EF' (sweep (combine erase) l) Bag.view (fee I) 1)
    (fun _ => (EF'.ret (view:=Bag.view) (Bag.empty I)).relabel (by rw [sweep,Bag.view_empty]))
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed])
  rw [sweep]
  have hm : 32 ≤ fee I := by unfold fee;omega
  exact (EF'.test (view:=Bag.view) ((compareAt erase i).mono hm le_rfl)
    (fun _ => (ih ()).mapRun (out:=Bag.view) (f:=insert i)
      (fun s => s.put i true) (fun s => s.put_cost _ _) (fun s => s.put_true _))
    (fun _ => ih ()) (by unfold fee;omega)).pad

def mergeAt [Numbered I] [InOrder I] [Listing I] (W : Wire) (h : Listing.fee I ≤ 3)
    (erase : Bool) (U V : Bag I) :
    EF' (merge (W:=W) erase U.view V.view) Bag.view (fee I) (2*price (Address.span I)+52) :=
  ((scan erase).onData (EC.pair (maskAt W h U) (maskAt W h V))).pad (by omega)

end Rank2.OnlineLocal.Invoice
