import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.BorderStep

/-! The fill loop invokes one resolved column procedure at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Rank2.Online.Batch.Border
open Reach OnlineLocal OnlineLocal.Border
variable {m d c a b : ℕ} {J : Type} [Fintype J] [Address J] [Listing J] {e : Tools d m}

@[macro_inline] def fillAllRaw (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (hj : Fintype.card J ≤ m*2) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (Reach.collect e J) (c+b+512) 9 := by
  let z := (Numbered.code (I:=Line m)).symm
  refine (spanLoop z (P:=fun l => EC (Reach.fill e J l) (c+b+512) 9)
    (fun _ => (blankAt d m J).mono (by omega) le_rfl)
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed];rfl)
  rw [Reach.fill]
  exact (ih ()).next (nextCall (e:=e) v s i hj he (by omega)) (next_paid _ _ _) (by omega)

set_option maxHeartbeats 800000 in
@[noinline, nospecialize] def fillAllExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (hj : Fintype.card J ≤ m*2) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c)
    (height : K → ℕ) (data : Storage (Both (Point d) (Both (Mat (Line m) (Line m)) (Mat (Line m) J))) K) :=
  (fillAllRaw v s J hj he hc).run height data

@[noinline, nospecialize] def fillAllJob (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (hj : Fintype.card J ≤ m*2) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (Reach.collect guarded.spec J) (c+b+512) 9 :=
  { run := fun height data => fillAllExec guarded v s J hj he hc height data
    ok := (fillAllRaw v s J hj he hc).ok
    same := (fillAllRaw v s J hj he hc).same }

@[macro_inline] def fillAll (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (hj : Fintype.card J ≤ m*2) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (Reach.collect e J) (c+b+512) 9 :=
  Guard.call (P:=fun g : Tools d m =>
      EC (resolve g.search g.piv g.align) c a → EC g.solve c b → EC (Reach.collect g J) (c+b+512) 9)
    (fun g v s => fillAllJob g v s J hj he hc)
    (e) v s

@[macro_inline] def completeRaw (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (z : ℕ) (hz : z=Fintype.card J) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (tested e J) (c+b+512) 32 := by
  by_cases hj : z ≤ m*2
  · have ht : Fintype.card J ≤ m*2 := hz ▸ hj
    rw [tested_eq _ ht]
    exact (fillAll (e:=e) v s J ht he hc).control.pad
  · have ht : ¬ Fintype.card J ≤ m*2 := hz ▸ hj
    rw [tested,ite_eq_right ht]
    exact (blankAt d m J).control.mono (by omega) (by decide)

set_option maxHeartbeats 800000 in
@[noinline, nospecialize] def completeExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (z : ℕ) (hz : z=Fintype.card J) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c)
    (height : K → ℕ) (data : Storage (Both (Point d) (Both (Mat (Line m) (Line m)) (Mat (Line m) J))) K) :=
  (completeRaw v s J z hz he hc).run height data

@[noinline, nospecialize] def completeJob (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (z : ℕ) (hz : z=Fintype.card J) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (tested guarded.spec J) (c+b+512) 32 :=
  { run := fun height data => completeExec guarded v s J z hz he hc height data
    ok := (completeRaw v s J z hz he hc).ok
    same := (completeRaw v s J z hz he hc).same }

@[macro_inline] def complete (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (z : ℕ) (hz : z=Fintype.card J) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (tested e J) (c+b+512) 32 :=
  Guard.call (P:=fun g : Tools d m =>
      EC (resolve g.search g.piv g.align) c a → EC g.solve c b → EC (tested g J) (c+b+512) 32)
    (fun g v s => completeJob g v s J z hz he hc)
    (e) v s

end Rank2.Online.Batch.Border
