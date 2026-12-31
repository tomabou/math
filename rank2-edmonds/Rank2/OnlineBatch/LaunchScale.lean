import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Schedule

/-! Compute the integer scale on demand, then install the corresponding
trial descriptors. The original real ceiling is used only in the
correctness proof. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch
open Large Large.Batch Polynomial
variable {Q l k d n p m a c N : ℕ} {s : Schedule Q l}

@[macro_inline] def computeScale {q : Stage d n p m} (Q : ℕ)
    (e : ∀ r, r=Scale.size Q m → EC q c a) (hp : AtLeast q m) :
    EC q (c+32) (a+33) where
  run h x :=
    let t := scale Q m
    let z := (e t.val (scale_eq Q m)).run h x
    ⟨z.val,t.work+z.work+16,max t.peak z.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hu := (e _ (scale_eq Q m)).ok h hx
    simp only [scale_peak,Nat.zero_max]
    exact ⟨hu.rep,hu.peak,hu.paid.prepare (hp h y) (scale_work Q m)⟩
  same := fun h g x =>
    let hz := (e _ (scale_eq Q m)).same h g x
    ⟨hz.1,congrArg (fun y => (scale Q m).work+y+16) hz.2⟩

namespace Uniform

def slope (Q k d n p m : ℕ) := multiplier Q k * limit (d+n+p+m)

@[macro_inline] def atScaleRaw (e : Uniform s k) (d n p m r : ℕ)
    (h : Ready l d n p m) (hr : r=Scale.size Q m) :
    EC (s.launch d n p m r h hr) (slope Q k d n p m-32) 5 := by
  let t := e.supply d m r h.2.2.2 hr
  have hw : allowance m r k + 1024 + 32 ≤ slope Q k d n p m := by
    rw [hr]
    exact required .. 
  exact t.drive h.1 h.2.1 h.2.2.1 (2305*r^816) (by omega)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def atScaleExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Schedule Q l))
    (e : Uniform guarded.spec k) (d n p m r : ℕ)
    (h : Ready l d n p m) (hr : r=Scale.size Q m)
    (height : K → ℕ) (data : Storage (SearchInput d n p m) K) :=
  (atScaleRaw e d n p m r h hr).run height data

@[noinline, nospecialize] def atScaleJob (guarded : Guard (Schedule Q l))
    (e : Uniform guarded.spec k) (d n p m r : ℕ)
    (h : Ready l d n p m) (hr : r=Scale.size Q m) :
    EC (guarded.spec.launch d n p m r h hr) (slope Q k d n p m-32) 5 :=
  { run := fun height data => atScaleExec guarded e d n p m r h hr height data
    ok := (atScaleRaw e d n p m r h hr).ok
    same := (atScaleRaw e d n p m r h hr).same }

@[macro_inline] def atScale (e : Uniform s k) (d n p m r : ℕ)
    (h : Ready l d n p m) (hr : r=Scale.size Q m) :
    EC (s.launch d n p m r h hr) (slope Q k d n p m-32) 5 :=
  Guard.call (P:=fun g : Schedule Q l =>
      Uniform g k → EC (g.launch d n p m r h hr) (slope Q k d n p m-32) 5)
    (fun g e => atScaleJob g e d n p m r h hr)
    (s) e

@[macro_inline] def startingRaw (e : Uniform s k) (d n p m : ℕ)
    (h : Ready l d n p m) :
    EC (s.launch d n p m (Scale.size Q m) h rfl) (slope Q k d n p m) 38 := by
  have hw := required Q k d n p m
  refine EC.mono (c:=slope Q k d n p m-32+32) ?_ (by unfold slope;omega) le_rfl
  refine computeScale Q ?_ ?_
  · intro r hr
    exact (e.atScale d n p m r h hr).adjust (by subst r; rfl)
  exact (e.supply d m _ h.2.2.2 rfl).fuel_price h.1 h.2.1 h.2.2.1

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def startingExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Schedule Q l))
    (e : Uniform guarded.spec k) (d n p m : ℕ)
    (h : Ready l d n p m)
    (height : K → ℕ) (data : Storage (SearchInput d n p m) K) :=
  (startingRaw e d n p m h).run height data

@[noinline, nospecialize] def startingJob (guarded : Guard (Schedule Q l))
    (e : Uniform guarded.spec k) (d n p m : ℕ)
    (h : Ready l d n p m) :
    EC (guarded.spec.launch d n p m (Scale.size Q m) h rfl) (slope Q k d n p m) 38 :=
  { run := fun height data => startingExec guarded e d n p m h height data
    ok := (startingRaw e d n p m h).ok
    same := (startingRaw e d n p m h).same }

@[macro_inline] def starting (e : Uniform s k) (d n p m : ℕ)
    (h : Ready l d n p m) :
    EC (s.launch d n p m (Scale.size Q m) h rfl) (slope Q k d n p m) 38 :=
  Guard.call (P:=fun g : Schedule Q l =>
      Uniform g k → EC (g.launch d n p m (Scale.size Q m) h rfl) (slope Q k d n p m) 38)
    (fun g e => startingJob g e d n p m h)
    (s) e

@[macro_inline] def runRaw (e : Uniform s k) (d n p m : ℕ) :
    EC (s.plan d n p m) (slope Q k d n p m) 39 := by
  rw [Schedule.plan]
  exact EC.branchD (fun h => e.starting d n p m h)
    (fun _ => EC.snd.seq (EC.snd.seq EC.snd))

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def runExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Schedule Q l))
    (e : Uniform guarded.spec k) (d n p m : ℕ)
    (height : K → ℕ) (data : Storage (SearchInput d n p m) K) :=
  (runRaw e d n p m).run height data

@[noinline, nospecialize] def runJob (guarded : Guard (Schedule Q l))
    (e : Uniform guarded.spec k) (d n p m : ℕ) :
    EC (guarded.spec.plan d n p m) (slope Q k d n p m) 39 :=
  { run := fun height data => runExec guarded e d n p m height data
    ok := (runRaw e d n p m).ok
    same := (runRaw e d n p m).same }

@[macro_inline] def run (e : Uniform s k) (d n p m : ℕ) :
    EC (s.plan d n p m) (slope Q k d n p m) 39 :=
  Guard.call (P:=fun g : Schedule Q l =>
      Uniform g k → EC (g.plan d n p m) (slope Q k d n p m) 39)
    (fun g e => runJob g e d n p m)
    (s) e

end Uniform
end Rank2.Online.Batch
