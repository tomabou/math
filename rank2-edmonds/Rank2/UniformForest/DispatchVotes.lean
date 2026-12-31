import Rank2.UniformForest.Tally
import Rank2.UniformForest.Admit

/-! The executable service for both bounded-gap scans. Interior
labels, tracks and source programs are erased before execution. -/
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

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

variable [Fintype I] [DecidableEq I]


structure Round (A : Wire) (m p : ℕ) (I : Type) where
  origin : Memory m p
  state : Memory m p
  book : Archive origin
  tracks : Tracks origin state
  sight : Sight A state
  column : I → Line m
  live : Bank A (Line m) Unit
  table : Bank A (Line m) I
  panel : state.nodes → Shelf A m
  target : Finset state.nodes

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

@[noinline,nospecialize] def totalRun (g : Guard (Round A m p I))
    (v : Ledger g.spec.book) (t : Chart g.spec.sight c b) (a : Columns g.spec.column)
    (d : Flags g.spec.state g.spec.target)
    (p₀ : Panels g.spec.state g.spec.target g.spec.panel c w)
    (h : ∀ i j, EC (g.spec.table i j) c w) (x : ∀ i, EC (g.spec.live i ()) c k)
    (hc : 2*b+k+w+528 ≤ c)
    (r₀ : K → ℕ) (y : Storage A K) :=
  (total g.spec.tracks v t a d p₀ h x hc).run r₀ y

noncomputable def Round.program (g : Round A m p I) :=
  Reserve.pollOn g.tracks g.book g.sight g.column g.live g.table g.panel g.target

@[noinline,nospecialize] def totalJob (g : Guard (Round A m p I))
    (v : Ledger g.spec.book) (t : Chart g.spec.sight c b) (a : Columns g.spec.column)
    (d : Flags g.spec.state g.spec.target)
    (p₀ : Panels g.spec.state g.spec.target g.spec.panel c w)
    (h : ∀ i j, EC (g.spec.table i j) c w) (x : ∀ i, EC (g.spec.live i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF' g.spec.program (Vote.view g.spec.state) c (512*(m+1)) where
  run r₀ y := totalRun g v t a d p₀ h x hc r₀ y
  ok := (total g.spec.tracks v t a d p₀ h x hc).ok
  same := (total g.spec.tracks v t a d p₀ h x hc).same

@[macro_inline] def poll (H : Tracks O Y) (v : Ledger book) (t : Chart s c b)
    (a : Columns e) (d : Flags Y U) (p₀ : Panels Y U R c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF' (Reserve.pollOn H book s e a₁ z₁ R U) (Vote.view Y) c (512*(m+1)) :=
  Guard.call (P:=fun g : Round A m p I =>
    Ledger g.book → Chart g.sight c b → Columns g.column →
    Flags g.state g.target → Panels g.state g.target g.panel c w →
    (∀ i j, EC (g.table i j) c w) → (∀ i, EC (g.live i ()) c k) →
    2*b+k+w+528 ≤ c → FF' g.program (Vote.view g.state) c (512*(m+1)))
    totalJob ⟨O,Y,book,H,s,e,a₁,z₁,R,U⟩ v t a d p₀ h x hc

end Queue
end Rank2.UniformForest
