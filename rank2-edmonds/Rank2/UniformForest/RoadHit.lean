import Rank2.UniformForest.Probes

/-! A tested hit in any member tree. The masks and tree itself occur
only in a guarded interface. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}


namespace Walk

structure Context (A : Wire) (m p : ℕ) where
  d : Support m
  b : Support m
  tree : Forest.Tree b
  sample : Sample A m (Option (Fin p))
  forecast : Bank A Unit (Line m)

variable {j : Context A m p}

@[macro_inline] def hit (a : Navigation.Lifts m)
    (v : Reader j.sample.read c b) (x : Row j.forecast c w)
    (hc : b+w+528 ≤ c)
    (r s : Fin m → Bool) (hr : ∀ i, r i = j.b i) (hs : ∀ i, s i = j.d i)
    (o : Fin m) (ho : o = j.tree.root) (L : Lead m (Fin p)) :
    FF (Forest.Road.hit a.read j.d j.tree j.sample j.forecast (levels m) L) c 15 :=
  (route a (f:=j.sample.a) (fun i => v.slot (.frozen i)) x (by omega)
    o ho L).bind (b':=14) fun g =>
      issueTwo v (by omega) r s hr hs g


set_option maxRecDepth 4096
@[noinline,nospecialize] def run (a : Navigation.Lifts m) (j : Guard (Context A m p))
    (v : Reader j.spec.sample.read c b) (x : Row j.spec.forecast c w)
    (hc : b+w+528 ≤ c)
    (r s : Fin m → Bool) (hr : ∀ i, r i = j.spec.b i) (hs : ∀ i, s i = j.spec.d i)
    (o : Fin m) (ho : o = j.spec.tree.root) (L : Lead m (Fin p))
    (h : K → ℕ) (y : Storage A K) :=
  (hit (j:=j.spec) a v x hc r s hr hs o ho L).run h y

@[noinline,nospecialize] def result (a : Navigation.Lifts m) (j : Guard (Context A m p))
    (v : Reader j.spec.sample.read c b) (x : Row j.spec.forecast c w)
    (hc : b+w+528 ≤ c)
    (r s : Fin m → Bool) (hr : ∀ i, r i = j.spec.b i) (hs : ∀ i, s i = j.spec.d i)
    (o : Fin m) (ho : o = j.spec.tree.root) (L : Lead m (Fin p)) :
    FF (Forest.Road.hit a.read j.spec.d j.spec.tree j.spec.sample j.spec.forecast
      (levels m) L) c 15 where
  run h y := run a j v x hc r s hr hs o ho L h y
  ok := (hit (j:=j.spec) a v x hc r s hr hs o ho L).ok
  same := (hit (j:=j.spec) a v x hc r s hr hs o ho L).same

@[macro_inline] def dispatch (a : Navigation.Lifts m) (c b w : ℕ)
    (j : Context A m p) :=
  Guard.call (P:=fun j : Context A m p =>
    Reader j.sample.read c b → Row j.forecast c w → b+w+528 ≤ c →
    ∀ (r s : Fin m → Bool), (∀ i, r i = j.b i) → (∀ i, s i = j.d i) →
    ∀ o : Fin m, o = j.tree.root → ∀ L : Lead m (Fin p),
    FF (Forest.Road.hit a.read j.d j.tree j.sample j.forecast (levels m) L) c 15)
    (result a) j

end Walk
end Queue
end Rank2.UniformForest
