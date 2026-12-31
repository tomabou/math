import Rank2.OnlineLocal.StockReply
import Rank2.OnlineLocal.Needs

/-! The complete query. The only capacity check inspects the
request, current size and old base address. The callee is entered
only after a valid dispatch, and the same returned layout is reused
for the update and for presentation of the new equations. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Stock
open Online Local Local.History Forest
variable {m k N d c b : ℕ}

def askFee (m k N c : ℕ) :=
  c + Assign.fee m (width k) + Assign.fee m (capacity k) + pay k N + 256
def askExtra (m N b : ℕ) := b+4*price m+19*price (N+1)+1350

set_option maxRecDepth 4096 in
def within (s : Stock m k N) (t : Slip m) (S : Bag (Fin m)) (e : Runner d (width k) 2 c b)
    (h : s.spec.addressable t.spec N) :
    FF' (Shelf.askWithin s.spec t.spec S.view e.routine.spec N) (Response.spec (N:=N))
      (askFee m k N c) (b+4*price m+18*price (N+1)+1250) := by
  let r := askFee m k N c
  have hc : c ≤ r := by unfold r askFee;omega
  have hm : 128 ≤ r := by unfold r askFee;omega
  have hw : 2*price (width k)+256 ≤ r := by unfold r askFee Assign.fee;omega
  have hd : Assign.fee m (width k)+Assign.fee m (capacity k)+2 ≤ r :=
    by unfold r askFee;omega
  have hr : pay k N ≤ r := by unfold r askFee;omega
  let z := (dispatch s t S d).forest.mono hd le_rfl
  unfold Shelf.askWithin
  refine (z.bind (b':=b+15*price (N+1)+980) (fun v => ?_)).pad (by clear * - m N b; omega)
  refine ((execute s t v.1 e hc hw).bind (b':=10*price (N+1)+656)
    (fun y => ?_)).pad (by clear * - m N b; omega)
  let w := (renew (Shelf.Tmp d m k N) s t y.1).forest.mono hr le_rfl
  refine (w.bind (b':=10*price (N+1)+653) (fun a => ?_)).pad (by clear * - m N b; omega)
  let i := (issue (Shelf.Tmp d m k N) s t v.1 v.2).forest.mono
    (c':=r) (by omega) le_rfl
  exact (i.bind (fun u => (reply s t v y a u d h).mono hm le_rfl)).pad (by clear * - m N b; omega)

def ask (s : Stock m k N) (t : Slip m) (S : Bag (Fin m)) (e : Runner d (width k) 2 c b) :
    FF' (Shelf.ask s.spec t.spec S.view e.routine.spec N) (Response.spec (N:=N))
      (askFee m k N c) (askExtra m N b) := by
  unfold Shelf.ask
  by_cases h : s.size ≤ N ∧ t.key ≤ N ∧ (s.home t).val ≤ N
  · have ht : s.spec.addressable t.spec N := h
    rw [ite_eq_left ht]
    exact (FF'.charge _ (s.home_cost t) (within s t S e ht)).pad (by unfold askExtra;omega)
  · have ht : ¬s.spec.addressable t.spec N := h
    rw [ite_eq_right ht]
    exact (FF'.charge _ (s.home_cost t) FF'.fail).pad (by unfold askExtra;omega)

theorem fetch_paid (a : Shelf m k) (t : Handle m) (v : Layout m (slots k)) (d N : ℕ) :
    EC.Pays (Shelf.fetch a t v d N) 1 := by
  intro K _ _ h x
  simp only [Shelf.fetch,Shelf.copy,Code.atIdx,Code.run,Run.bind,Run.step,Run.pure]
  omega

theorem ask_paid (s : Stock m k N) (t : Slip m) (S : Bag (Fin m))
    (f : Square.Routine d (width k) 2) :
    Needs (Shelf.ask s.spec t.spec S.view f N) := by
  unfold Shelf.ask
  split
  · unfold Shelf.askWithin
    apply Needs.following (dispatch s t S d)
    intro v
    exact ((Needs.after (fetch_paid _ _ _ _ _) _).retain).bind _
  exact Needs.fail

end Rank2.OnlineLocal.Stock
