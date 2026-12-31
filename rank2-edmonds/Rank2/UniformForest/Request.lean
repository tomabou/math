import Rank2.UniformForest.Ask

/-! A reusable, compiled access to a notice without generating any
logical specification of the row or the forest. -/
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


structure Claims (A : Wire) (m p : ℕ) where
  forest : Memory m p
  q : Circuit.Reader A (Key m (Channel p) Unit)
  f : Bank A Unit (Line m)
  rows : Code A (Forecast.Rows m)

@[noinline,nospecialize] def askRun (D : Sheet m) (t : Record m p)
    (g : Guard (Claims A m p)) (hd : Describes D g.spec.forest)
    (v : Reader g.spec.q c b) (x : Row g.spec.f c k) (e : EC g.spec.rows c w)
    (hc : max b k+w+528 ≤ c) (j : Line m)
    (h : K → ℕ) (y : Storage A K) :=
  (ask hd t v x e hc j).run h y

@[noinline,nospecialize] def request (D : Sheet m) (t : Record m p)
    (g : Guard (Claims A m p)) (hd : Describes D g.spec.forest)
    (v : Reader g.spec.q c b) (x : Row g.spec.f c k) (e : EC g.spec.rows c w)
    (hc : max b k+w+528 ≤ c) (j : Line m) :
    FF' (g.spec.forest.notice (t.view g.spec.forest) g.spec.rows g.spec.q g.spec.f j)
      Notice.view c 18 where
  run h y := askRun D t g hd v x e hc j h y
  ok := (ask hd t v x e hc j).ok
  same := (ask hd t v x e hc j).same

@[macro_inline] def asked (hd : Describes D Y) (t : Record m p)
    (v : Reader q c b) (x : Row f c k) (e : EC u c w) (hc : max b k+w+528 ≤ c)
    (j : Line m) :
    FF' (Y.notice (t.view Y) u q f j) Notice.view c 18 :=
  Guard.call (P:=fun g : Claims A m p =>
    Describes D g.forest → Reader g.q c b → Row g.f c k → EC g.rows c w →
    max b k+w+528 ≤ c → ∀ j, FF' (g.forest.notice (t.view g.forest) g.rows
      g.q g.f j) Notice.view c 18)
    (request D t) ⟨Y,q,f,u⟩ hd v x e hc j

end Queue
end Rank2.UniformForest
