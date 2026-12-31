import Rank2.UniformForest.Queries

/-! Export the compiled survey probes with the source banks erased. -/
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


namespace Chart
variable [Fintype I] {x : Bank A (Fin n) I} {l₀ : Bank A (Fin n) (Line m)}

@[macro_inline] def primary (t : Chart s c b) (a : Columns e)
    (f : ∀ i j, EC (l₀ i j) c k) (h : ∀ i j, EC (x i j) c w)
    (hc : 2*b+k+w+528 ≤ c) :
    FF (s.search l₀ e x) c 24 :=
  Guard.call (P:=fun g : Main.Source A n m p I =>
    Chart g.sight c b → Columns g.column →
    (∀ i j, EC (g.left i j) c k) → (∀ i j, EC (g.primary i j) c w) →
    2*b+k+w+528 ≤ c → FF (g.sight.search g.left g.column g.primary) c 24)
    Main.search ⟨Y,s,e,l₀,x,fun _ _ => .lit false⟩ t a f h hc

@[macro_inline] def secondary (t : Chart s c b) (a : Columns e)
    (h : ∀ i j, EC (z₁ i j) c w) (hc : 2*b+w+528 ≤ c) (i : Fin m) :
    FF' (Archive.visit s e z₁ i) (Option.map Entry.view) c 24 :=

  Guard.call (P:=fun g : Main.Source A 0 m p I =>
    Chart g.sight c b → Columns g.column → (∀ i j, EC (g.secondary i j) c w) →
    2*b+w+528 ≤ c → ∀ i, FF' (Archive.visit g.sight g.column g.secondary i)
      (Option.map Entry.view) c 24)
    Main.visit ⟨Y,s,e,fun _ _ => .lit false,fun _ _ => .lit false,z₁⟩ t a h hc i

end Chart
end Queue
end Rank2.UniformForest
