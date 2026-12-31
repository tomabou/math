import Rank2.OnlineLocal.Records
import Rank2.OnlineLocal.IterateCode
import Rank2.Internal.DeltaCollect

/-! A paid tabulation for the blank mask, followed by one write
per sparse key. The same keys finance their own traversal. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.DeltaRun
open Online Local.Delta Large
variable {m a c : ℕ} {W : Wire}

theorem paid (W : Wire) (l : List (Line m)) :
    EC.Pays (paint (W:=W) l) l.length := by
  induction l with
  | nil => intro K _ _ h x;exact Nat.zero_le _
  | cons i l ih =>
    intro K _ _ h x;have := ih K h x
    simp only [paint,List.length_cons,Code.run,Run.bind,Run.step]
    omega

def fill (W : Wire) : (l : List (Line m)) → EC (paint (W:=W) l) 32 4
  | [] => EC.tab (fun _ => EC.flag false) (by rw [show Listing.fee (Line m) = 3 from rfl];decide)
  | i::l => (EC.write (fill W l) (.addr i) (.flag true)).pad

def maskAt (W : Wire) (s : Bag (Line m)) : EC (mask (W:=W) s.view) (toll m+48) (toll m+21) := by
  let r := s.list
  have hs : Survey r r.val.length (toll m+16) := by
    apply Survey.byCount s.list_cost
    have hl : r.val.length = s.count := by rw [show r.val = _ from s.list_val,length_ordered,s.card]
    rw [hl,Nat.mul_succ,Nat.add_mul]
    change toll m * _ + 16 ≤ _
    omega
  exact ((EC.fund r hs (fill W r.val) (paid W r.val)).mono (by omega) (by omega)).relabel
    (by rw [show r.val = _ from s.list_val];rfl)

@[macro_inline] def choose {p : Line m → Code W Flag} (f : ∀ i, EC (p i) c a)
    (hc : a+4 ≤ c) : EF (select p) c 1 := by
  let z := (Numbered.code (I:=Line m)).symm
  refine (spanLoop z (P:=fun l => EF (gather p l) c 1)
    (fun _ => EF.ret [])
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed];rfl)
  exact (EF'.test (view:=id) (f i)
    (fun _ => (ih ()).map (f:=List.cons i) (List.cons i) (fun _ => rfl))
    (fun _ => ih ()) (by omega)).pad

end Rank2.OnlineLocal.DeltaRun
