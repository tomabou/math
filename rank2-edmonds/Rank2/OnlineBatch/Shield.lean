import Rank2.OnlineBatch.Bundle

/-! Compilation boundaries for large numerical expressions.
The execution of a product invokes both input evaluators once, in order. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.SchemeEC
open Large Listing
variable {N w H D c a b : ℕ} {u : Scheme N w H D} {A : Wire}
    {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
    {p : Code A (Mat I J)} {q : Code A (Mat J T)} {s : Code A (Mat I J)}

@[macro_inline] def mulERaw (f : SchemeEC u) (e : EC p c a) (d : EC q c b)
    (hc : 8+fee I+fee T+fee J ≤ c := by decide) :
    EC (u.times p q) c (a+b+2) :=
  f.times e d hc

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def mulEExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel × Code A (Mat I J) × Code A (Mat J T)))
    (f : SchemeEC guarded.spec.1.scheme) (e : EC guarded.spec.2.1 c a) (d : EC guarded.spec.2.2 c b)
    (hc : 8+fee I+fee T+fee J ≤ c)
    (height : K → ℕ) (data : Storage (A) K) :=
  (mulERaw f e d hc).run height data

@[noinline, nospecialize] def mulEJob (guarded : Guard (Kernel × Code A (Mat I J) × Code A (Mat J T)))
    (f : SchemeEC guarded.spec.1.scheme) (e : EC guarded.spec.2.1 c a) (d : EC guarded.spec.2.2 c b)
    (hc : 8+fee I+fee T+fee J ≤ c) :
    EC (guarded.spec.1.scheme.times guarded.spec.2.1 guarded.spec.2.2) c (a+b+2) :=
  { run := fun height data => mulEExec guarded f e d hc height data
    ok := (mulERaw f e d hc).ok
    same := (mulERaw f e d hc).same }

@[macro_inline] def mulE (f : SchemeEC u) (e : EC p c a) (d : EC q c b)
    (hc : 8+fee I+fee T+fee J ≤ c := by decide) :
    EC (u.times p q) c (a+b+2) :=
  Guard.call (P:=fun g : Kernel × Code A (Mat I J) × Code A (Mat J T) =>
      SchemeEC g.1.scheme → EC g.2.1 c a → EC g.2.2 c b → EC (g.1.scheme.times g.2.1 g.2.2) c (a+b+2))
    (fun g f e d => mulEJob g f e d hc)
    ((Kernel.mk u,p,q)) f e d

@[macro_inline] def invERaw (f : SchemeEC u) (e : EC p c a)
    (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (u.pinv p) c (a+3) :=
  f.pinv e hc

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def invEExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel × Code A (Mat I J)))
    (f : SchemeEC guarded.spec.1.scheme) (e : EC guarded.spec.2 c a)
    (hc : 8+fee I+fee J ≤ c)
    (height : K → ℕ) (data : Storage (A) K) :=
  (invERaw f e hc).run height data

@[noinline, nospecialize] def invEJob (guarded : Guard (Kernel × Code A (Mat I J)))
    (f : SchemeEC guarded.spec.1.scheme) (e : EC guarded.spec.2 c a)
    (hc : 8+fee I+fee J ≤ c) :
    EC (guarded.spec.1.scheme.pinv guarded.spec.2) c (a+3) :=
  { run := fun height data => invEExec guarded f e hc height data
    ok := (invERaw f e hc).ok
    same := (invERaw f e hc).same }

@[macro_inline] def invE (f : SchemeEC u) (e : EC p c a)
    (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (u.pinv p) c (a+3) :=
  Guard.call (P:=fun g : Kernel × Code A (Mat I J) =>
      SchemeEC g.1.scheme → EC g.2 c a → EC (g.1.scheme.pinv g.2) c (a+3))
    (fun g f e => invEJob g f e hc)
    ((Kernel.mk u,p)) f e

@[macro_inline] def subERaw (e : EC p c a) (d : EC s c b) (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (Scheme.minus p s) c (a+b+fee I+3) :=
  minus e d hc

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def subEExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Code A (Mat I J) × Code A (Mat I J)))
    (e : EC guarded.spec.1 c a) (d : EC guarded.spec.2 c b) (hc : 8+fee I+fee J ≤ c)
    (height : K → ℕ) (data : Storage (A) K) :=
  (subERaw e d hc).run height data

@[noinline, nospecialize] def subEJob (guarded : Guard (Code A (Mat I J) × Code A (Mat I J)))
    (e : EC guarded.spec.1 c a) (d : EC guarded.spec.2 c b) (hc : 8+fee I+fee J ≤ c) :
    EC (Scheme.minus guarded.spec.1 guarded.spec.2) c (a+b+fee I+3) :=
  { run := fun height data => subEExec guarded e d hc height data
    ok := (subERaw e d hc).ok
    same := (subERaw e d hc).same }

@[macro_inline] def subE (e : EC p c a) (d : EC s c b) (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (Scheme.minus p s) c (a+b+fee I+3) :=
  Guard.call (P:=fun g : Code A (Mat I J) × Code A (Mat I J) =>
      EC g.1 c a → EC g.2 c b → EC (Scheme.minus g.1 g.2) c (a+b+fee I+3))
    (fun g e d => subEJob g e d hc)
    ((p,s)) e d

@[macro_inline] def addERaw (e : EC p c a) (d : EC s c b) (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (Scheme.plus p s) c (a+b+fee I+3) :=
  plus e d hc

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def addEExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Code A (Mat I J) × Code A (Mat I J)))
    (e : EC guarded.spec.1 c a) (d : EC guarded.spec.2 c b) (hc : 8+fee I+fee J ≤ c)
    (height : K → ℕ) (data : Storage (A) K) :=
  (addERaw e d hc).run height data

@[noinline, nospecialize] def addEJob (guarded : Guard (Code A (Mat I J) × Code A (Mat I J)))
    (e : EC guarded.spec.1 c a) (d : EC guarded.spec.2 c b) (hc : 8+fee I+fee J ≤ c) :
    EC (Scheme.plus guarded.spec.1 guarded.spec.2) c (a+b+fee I+3) :=
  { run := fun height data => addEExec guarded e d hc height data
    ok := (addERaw e d hc).ok
    same := (addERaw e d hc).same }

@[macro_inline] def addE (e : EC p c a) (d : EC s c b) (hc : 8+fee I+fee J ≤ c := by decide) :
    EC (Scheme.plus p s) c (a+b+fee I+3) :=
  Guard.call (P:=fun g : Code A (Mat I J) × Code A (Mat I J) =>
      EC g.1 c a → EC g.2 c b → EC (Scheme.plus g.1 g.2) c (a+b+fee I+3))
    (fun g e d => addEJob g e d hc)
    ((p,s)) e d

end Rank2.Online.Batch.SchemeEC
