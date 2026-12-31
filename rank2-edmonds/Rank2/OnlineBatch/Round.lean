import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Survey
import Rank2.OnlineBatch.Evaluate

/-! A round is one call of the color-and-trial algorithm after
recomputing the chart from the original input. The initial support
pass already pays for preparing all row labels. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch.FactoryEC
open Large Large.Batch Listing Polynomial
variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Resources d m r G R Z}
variable {n p : ℕ}

@[macro_inline] def roundRaw (e : FactoryEC u k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (hc : allowance m r k ≤ c) :
    EF (Round.run u hi hj) c 591 := by
  have hw := admissible hc
  let a := active d n p m (c:=c-8) (by omega)
  rw [Round.run]
  refine EF'.bind (a:=13) (b:=540+1+35+1) (a.mono (by omega) le_rfl) ?_
  intro t
  exact (e.survey t hm ((Fintype.card_fin n).le.trans hi)
    ((Fintype.card_fin p).le.trans hj) (by change 1 ≤ 3;decide) (by change 1 ≤ 3;decide) hc).pre
      (e.full.initial d n p t.group (by omega))

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def roundExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (SearchInput d n p m) K) :=
  (roundRaw e hm hi hj hc).run height data

@[noinline, nospecialize] def roundJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (hc : allowance m r k ≤ c) :
    EF (Round.run guarded.spec.resource hi hj) c 591 :=
  { run := fun height data => roundExec guarded e hm hi hj hc height data
    ok := (roundRaw e hm hi hj hc).ok
    same := (roundRaw e hm hi hj hc).same }

@[macro_inline] def round (e : FactoryEC u k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (hc : allowance m r k ≤ c) :
    EF (Round.run u hi hj) c 591 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF (Round.run g.resource hi hj) c 591)
    (fun g e => roundJob g e hm hi hj hc)
    (Factory.mk u) e

end Rank2.Online.Batch.FactoryEC
