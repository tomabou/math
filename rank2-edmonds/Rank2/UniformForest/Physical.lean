import Rank2.UniformForest.DispatchVotes

/-! Materialized finite enumerators for dynamic lane indices. -/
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


variable [fi : Fintype I] {x : Bank A (Fin n) I} {l₀ : Bank A (Fin n) (Line m)}

@[macro_inline] def primaryWith (phys : Unit → Fintype I)
    (t : Chart s c b) (a : Columns e)
    (f : ∀ i j, EC (l₀ i j) c k) (h : ∀ i j, EC (x i j) c w)
    (hc : 2*b+k+w+528 ≤ c) :
    FF (s.search l₀ e x) c 24 := by
  let physical := phys ()
  have hh : fi = physical := Subsingleton.elim _ _
  subst fi
  letI := physical
  exact t.primary a f h hc

@[macro_inline] def pollWith (phys : Unit → Fintype I)
    (H : Tracks O Y) (v : Ledger book) (t : Chart s c b)
    (a : Columns e) (d : Flags Y U) (p₀ : Panels Y U R c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) :
    FF' (Reserve.pollOn H book s e a₁ z₁ R U) (Vote.view Y) c (512*(m+1)) := by
  let physical := phys ()
  have hh : fi = physical := Subsingleton.elim _ _
  subst fi
  letI := physical
  exact poll H v t a d p₀ h x hc

end Queue
end Rank2.UniformForest
