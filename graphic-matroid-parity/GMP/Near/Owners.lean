import GMP.Near.Owners.Rates

/-!
# Non-tiny lists

Use the common catalog with `Bounds.provision`, `start_law`,
`respond` and `stop_law`. The set of row coordinates stored in
the temporary dictionary may change between epochs, via `retag`.
One setup and query price polynomial is available from
`Paid.poly`. Its variables are the width of the longest list/cut
budget and the scalar evaluation cost.
-/

namespace GMP.Near.Owners

open GMP.Near.Bins (Snapshot Cuts Access owners file)
open GMP.Near.Filter (Descriptor Pack)
open GMP.Near.Aggregate (Choice)
open GMP.Near.Short (Columns Menu pos)

variable {E : Type} {a : Account} {p : Pack E} {g : Access E} {rev d : Bool} {S : Snapshot E}
  {f : Descriptor} {U : Menu} {x : Choice} {cols : Columns} {m : ℕ}
  {y : Bins.Feed} {z : Bins.Depot} {c : Cuts} {e : E} {P : ℕ → Prop}
  {k : ℕ} {s : Source k} {q : Near.Row k}

theorem respond (b : Paid p g rev a.r) (good : Good y z m a.s)
    (names : Bins.Honors (z,c) S g) (valid : S.valid e) (order : Short.Ordered U z c)
    (enc : Filter.Encoded p S (file z) f a.C)
    (h : Filter.Clipped p (file z) f U x rev cols e a.C (inside s q) S)
    (menu : Short.Matches d s q y.1.2 U S x P) (tour : Short.Exact d s q y.1.2 rev cols)
    (pair : ∀ i, inside s q i →
      U.positive (Aggregate.copy x false) i (pos y.1.2 i) ∨
      U.positive (Aggregate.copy x true) i (pos y.1.2 i)) :
    Catalog.Direct (catalog p rev g) (a.ledger f) U c S e cols x s q y.1.1 P :=
  Context.direct (m := m) (z := z) (R := inside s q)
    ⟨b,good,aims tour menu pair,names,order,valid,enc,h⟩ (fun _ i j => ⟨i,j⟩)

theorem certified (d rev : Bool) (i : ℕ)
    (p : Pack E) (a : Access E) (g : Bins.Gate E) (picker : Short.Picker E) :
    ∃ u r C, Aggregate.Uniform d i a g u ∧ Bounds p a rev r ∧ Catalog.GatherBound picker C := by
  obtain ⟨u,p'⟩ := Aggregate.uniform d i a g
  obtain ⟨r,b⟩ := uniform_bounds p a rev
  obtain ⟨C,c⟩ := Catalog.gather_bound picker
  exact ⟨u,r,C,p',b,c⟩

end GMP.Near.Owners
