import Rank2.UniformForest.Ray

/-! Compile the exterior test once with the shelf type and all masks
erased. -/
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

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}


namespace Surface

structure Info (A : Wire) (m p : ℕ) (I : Type) where
  states : Memory m p
  sight : Sight A states
  column : I → Line m
  panel : Shelf A m
  z : Bank A (Line m) I
  live : Bank A (Line m) Unit

variable [Fintype I]

@[noinline,nospecialize] def run (g : Guard (Info A m p I)) (v : Chart g.spec.sight c b)
    (o : Ref g.spec.states) (ho : g.spec.states.forest.selected o.idx)
    (a : Columns g.spec.column) (r : Panel g.spec.panel c w)
    (h : ∀ i j, EC (g.spec.z i j) c w) (x : ∀ i, EC (g.spec.live i ()) c k)
    (hc : 2*b+k+w+528 ≤ c)
    (r₀ : K → ℕ) (y : Storage A K) :=
  (v.inspect o ho a r h x hc).run r₀ y

noncomputable def action (g : Info A m p I) (o : Ref g.states)
    (ho : g.states.forest.selected o.idx) :=
  g.sight.searchRay ⟨o.idx,ho⟩ (Sum.elim g.column g.panel.column)
    (roll g.column g.panel.order) g.live
    (fun i => Sum.elim (g.z i) (g.panel.bank i))

@[noinline,nospecialize] def compile (g : Guard (Info A m p I)) (v : Chart g.spec.sight c b)
    (o : Ref g.spec.states) (ho : g.spec.states.forest.selected o.idx)
    (a : Columns g.spec.column) (r : Panel g.spec.panel c w)
    (h : ∀ i j, EC (g.spec.z i j) c w) (x : ∀ i, EC (g.spec.live i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF (action g.spec o ho) c 24 where
  run r₀ y := run g v o ho a r h x hc r₀ y
  ok := (v.inspect o ho a r h x hc).ok
  same := (v.inspect o ho a r h x hc).same

@[macro_inline] def expose (v : Chart s c b) (o : Ref Y) (ho : Y.forest.selected o.idx)
    (a : Columns e) (r : Panel P c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF (s.searchRay ⟨o.idx,ho⟩ (Sum.elim e P.column) (roll e P.order)
      a₁ (fun i => Sum.elim (z₁ i) (P.bank i))) c 24 :=
  Guard.call (P:=fun g : Info A m p I =>
    Chart g.sight c b → ∀ (o : Ref g.states) (ho : g.states.forest.selected o.idx),
      Columns g.column → Panel g.panel c w →
      (∀ i j, EC (g.z i j) c w) → (∀ i, EC (g.live i ()) c k) →
      2*b+k+w+528 ≤ c → FF (action g o ho) c 24)

    compile ⟨Y,s,e,P,z₁,a₁⟩ v o ho a r h x hc

end Surface
end Queue
end Rank2.UniformForest
