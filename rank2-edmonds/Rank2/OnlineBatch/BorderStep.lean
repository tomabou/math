import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Border

/-! Bordered column extension with a guarded scan. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Rank2.Online.Batch.Border
open Reach OnlineLocal.Border
variable {m d c a b : ℕ} {J : Type} [Fintype J] [Address J] [Listing J] {e : Tools d m}

@[macro_inline] def nextCallRaw (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (k : Line m) (hj : Fintype.card J ≤ m*2)
    (he : Listing.fee J ≤ 1) (hc : a+b+256 ≤ c) :
    EC (Reach.next e J k) (c+5) (b+128) := by
  let r := Listing.make (I:=Place m J) ()
  let u : EC (Reach.seek e J) c 7 := (scanLoop (e:=e) v s r.val hc).relabel (by
    simp only [r,Listing.order,Reach.seek,OnlineLocal.First.search])
  let x := (EC.pair .snd ((prepareAt (e:=e) s J (by omega)).seq u)).seq
    ((storeAt k).mono (by omega) le_rfl)
  have hfee : Listing.fee (Place m J) ≤ 5 := by
    change 3+Listing.fee J+1 ≤ 5
    omega
  exact (x.fund _ (Survey.listing _) (slots_paid e k hj)).mono (by omega) (by omega)

set_option maxHeartbeats 800000 in
@[noinline, nospecialize] def nextCallExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (k : Line m) (hj : Fintype.card J ≤ m*2)
    (he : Listing.fee J ≤ 1) (hc : a+b+256 ≤ c)
    (height : K → ℕ) (data : Storage (ReadIn d m J) K) :=
  (nextCallRaw v s k hj he hc).run height data

@[noinline, nospecialize] def nextCallJob (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (k : Line m) (hj : Fintype.card J ≤ m*2)
    (he : Listing.fee J ≤ 1) (hc : a+b+256 ≤ c) :
    EC (Reach.next guarded.spec J k) (c+5) (b+128) :=
  { run := fun height data => nextCallExec guarded v s k hj he hc height data
    ok := (nextCallRaw v s k hj he hc).ok
    same := (nextCallRaw v s k hj he hc).same }

@[macro_inline] def nextCall (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (k : Line m) (hj : Fintype.card J ≤ m*2)
    (he : Listing.fee J ≤ 1) (hc : a+b+256 ≤ c) :
    EC (Reach.next e J k) (c+5) (b+128) :=
  Guard.call (P:=fun g : Tools d m =>
      EC (resolve g.search g.piv g.align) c a → EC g.solve c b → EC (Reach.next g J k) (c+5) (b+128))
    (fun g v s => nextCallJob g v s k hj he hc)
    (e) v s

end Rank2.Online.Batch.Border
