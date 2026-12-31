import Rank2.UniformForest.Search

/-! A single compiled probe for arbitrary row, column, and projected
bank specifications. -/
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

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}


namespace Main

structure Source (A : Wire) (n m p : ℕ) (I : Type) where
  states : Memory m p
  sight : Sight A states
  column : I → Line m
  left : Bank A (Fin n) (Line m)
  primary : Bank A (Fin n) I
  secondary : Bank A (Line m) I

variable [Fintype I]

@[noinline,nospecialize] def searchRun (g : Guard (Source A n m p I))
    (t : Chart g.spec.sight c b) (a : Columns g.spec.column)
    (f : ∀ i j, EC (g.spec.left i j) c k)
    (h : ∀ i j, EC (g.spec.primary i j) c w) (hc : 2*b+k+w+528 ≤ c)
    (d : K → ℕ) (y : Storage A K) :=
  (t.search a (l₀:=g.spec.left) (x:=g.spec.primary) f h hc).run d y

@[noinline,nospecialize] def search (g : Guard (Source A n m p I))
    (t : Chart g.spec.sight c b) (a : Columns g.spec.column)
    (f : ∀ i j, EC (g.spec.left i j) c k)
    (h : ∀ i j, EC (g.spec.primary i j) c w) (hc : 2*b+k+w+528 ≤ c) :
    FF (g.spec.sight.search g.spec.left g.spec.column g.spec.primary) c 24 where
  run d y := searchRun g t a f h hc d y
  ok := (t.search a (l₀:=g.spec.left) (x:=g.spec.primary) f h hc).ok
  same := (t.search a (l₀:=g.spec.left) (x:=g.spec.primary) f h hc).same

@[noinline,nospecialize] def visitRun (g : Guard (Source A n m p I))
    (t : Chart g.spec.sight c b) (a : Columns g.spec.column)
    (h : ∀ i j, EC (g.spec.secondary i j) c w) (hc : 2*b+w+528 ≤ c) (i : Fin m)
    (d : K → ℕ) (y : Storage A K) :=
  (t.visit a (z₁:=g.spec.secondary) h hc i).run d y

@[noinline,nospecialize] def visit (g : Guard (Source A n m p I))
    (t : Chart g.spec.sight c b) (a : Columns g.spec.column)
    (h : ∀ i j, EC (g.spec.secondary i j) c w) (hc : 2*b+w+528 ≤ c) (i : Fin m) :
    FF' (Archive.visit g.spec.sight g.spec.column g.spec.secondary i)
      (Option.map Entry.view) c 24 where
  run d y := visitRun g t a h hc i d y
  ok := (t.visit a (z₁:=g.spec.secondary) h hc i).ok
  same := (t.visit a (z₁:=g.spec.secondary) h hc i).same

end Main
end Queue
end Rank2.UniformForest
