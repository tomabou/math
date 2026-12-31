import Rank2.OnlineBatch.Tariff
import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Round

/-! The loop dispatches a new round only on the branch that increased
the potential. The initial scan funds the charged loop and scale
preparation, uniformly over every control history. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch.FactoryEC
open Large Large.Batch Listing Polynomial
variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Resources d m r G R Z}
variable {n p : ℕ}

theorem paid (e : FactoryEC u k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    Toll (Round.run u hi hj).keep m := by
  let a := e.round hm hi hj (c:=allowance m r k) le_rfl
  have hp : AtLeast (Round.run u hi hj).finish m := by
    unfold Round.run
    intro K _ _ h x
    exact Toll.prefix (support_price d n p m) h x
  intro K _ _ h x
  exact Toll.keep (a.toll hp) h x

theorem fuel_price (e : FactoryEC u k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    AtLeast (Fuel.code u hi hj) m := by
  have ht : 0 < 2305*r^816 := Nat.mul_pos (by decide) (pow_pos u.core.one _)
  obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Fuel.code,he,Fuel.run]
  intro K _ _ h x
  exact Toll.route (a:=m) (b:=0) (e.paid hm hi hj) (fun _ => AtLeast.none _) h x

/-- Reserve the index lists in the ambient chart, its transpose, the two
incidence tables and the original-variable menus. Each row or column
interval has separate slots for its source and both chart orientations.
The single and double copies of the variable interval are charged even
if the mathematical index of a continuation is erased by the compiler. -/
def roundHeaders (n p m : ℕ) := 16*(n+p)+96*m+16

theorem roundHeaders_le (hm : 0<m) (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    roundHeaders n p m ≤ 368*m := by
  unfold roundHeaders
  unfold width at hi hj
  omega

@[macro_inline] def driveRaw (e : FactoryEC u k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (i : ℕ)
    (hc : allowance m r k + 1024 ≤ c) :
    EC (Fuel.run u hi hj i) c 5 := by
  let x := e.round hm hi hj (c:=c-1024) (by omega)
  refine descend (P:=fun s => EC (Fuel.run u hi hj s) c 5) ?_ ?_ i
  · intro _
    rw [Fuel.run]
    exact EC.snd.seq (EC.snd.seq EC.snd)
  intro i next
  rw [Fuel.run]
  let step := x.keep.headers (d:=368) (b:=0) (roundHeaders n p m)
    (e.paid hm hi hj) (roundHeaders_le hm hi hj)
  refine resumeCode (k:=26) step ?_
    (Toll.finish (Toll.weaken (e.paid hm hi hj) hm)) (by omega) (by omega)
  intro b
  let v : EC (Fuel.next d n p m) c 19 := by emit_ec
  exact EC.branchI (fun _ => v.seq (next ())) (fun _ => EC.snd)

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def driveExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (i : ℕ)
    (hc : allowance m r k + 1024 ≤ c)
    (height : K → ℕ) (data : Storage (SearchInput d n p m) K) :=
  (driveRaw e hm hi hj i hc).run height data

@[noinline, nospecialize] def driveJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (i : ℕ)
    (hc : allowance m r k + 1024 ≤ c) :
    EC (Fuel.run guarded.spec.resource hi hj i) c 5 :=
  { run := fun height data => driveExec guarded e hm hi hj i hc height data
    ok := (driveRaw e hm hi hj i hc).ok
    same := (driveRaw e hm hi hj i hc).same }

@[macro_inline] def drive (e : FactoryEC u k) (hm : 0<m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) (i : ℕ)
    (hc : allowance m r k + 1024 ≤ c) :
    EC (Fuel.run u hi hj i) c 5 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EC (Fuel.run g.resource hi hj i) c 5)
    (fun g e => driveJob g e hm hi hj i hc)
    (Factory.mk u) e

end Rank2.Online.Batch.FactoryEC
