import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Meeting

/-! Attempt one trial and replace the point only if both the numerical
test and the shared determinant conditions have been met. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch.FactoryEC
open Large Large.Batch Listing Polynomial
variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Resources d m r G R Z}
variable {I J Y : Type}
    [Fintype I] [Address I] [Listing I] [Numbered I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype Y] [Address Y] [Listing Y] [DecidableEq Y]

@[macro_inline] def turnRaw (e : FactoryEC u k) (t : Registered m r) (J : Type)
    (h : Trial.Layout m r I Y t.logical.Blocks)
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EF (Turn.run u t.logical J h) c 768 := by
  have hk := e.enough
  let s := runGear e.gear h t.marks (by omega)
    (by change fee I+fee Y+1 ≤ 12;omega) hc
  rw [Turn.run]
  refine EF'.mono (a:=7+1+512+1+1+(200+1)+1) ?_ le_rfl (by omega)
  refine EF'.withData s (b:=7) (d:=200) ?_ ?_
  · emit_ec
  intro i
  cases i with
  | false => exact (EC.fst.seq (EC.snd.seq EC.fst)).mono le_rfl (by decide)
  | true =>
    change EC (Code.seq (Turn.submit d m I J Y) (Meeting.write u t.logical I J Y)) c 200
    refine EC.mono (a:=27+147+1) ?_ le_rfl (by decide)
    exact EC.seq (a:=27) (by emit_ec) (e.publish t I J Y hi hf hc)

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def turnExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r) (J : Type)
    (h : Trial.Layout m r I Y t.logical.Blocks)
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Turn.Input d m I J Y) K) :=
  (turnRaw e t J h hi hf hc).run height data

@[noinline, nospecialize] def turnJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r) (J : Type)
    (h : Trial.Layout m r I Y t.logical.Blocks)
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EF (Turn.run guarded.spec.resource t.logical J h) c 768 :=
  { run := fun height data => turnExec guarded e t J h hi hf hc height data
    ok := (turnRaw e t J h hi hf hc).ok
    same := (turnRaw e t J h hi hf hc).same }

@[macro_inline] def turn (e : FactoryEC u k) (t : Registered m r) (J : Type)
    (h : Trial.Layout m r I Y t.logical.Blocks)
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EF (Turn.run u t.logical J h) c 768 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EF (Turn.run g.resource t.logical J h) c 768)
    (fun g e => turnJob g e t J h hi hf hc)
    (Factory.mk u) e

end Rank2.Online.Batch.FactoryEC
