import GMP.Near.Tiny.Rates

/-!
# Tiny lists

Use `Catalog.prepare_spec` with `Bounds.provision`, and
`Catalog.activate_spec` with `Bounds.begin`. Queries use
`Catalog.ask_spec` with `service`, and the next epoch uses
`Catalog.release_spec` with `stop_law`. These operations share
one ledger throughout the batch, including all cursor, assertion,
and direct-list credit.
-/

namespace GMP.Near.Tiny

variable {E : Type} {i k : ℕ} {rev f : Bool}
    {a : Bins.Access E} {g : Bins.Gate E} {r : Rates}
    {s : Source i} {u : Aggregate.Axes} {m : ℕ}

def setupParameters (f : Bool) (s : Source i) (chip K : ℕ) : Params :=
  (chip,Catalog.extent f s,K)

def Supplied (k : ℕ) (r : Rates) (u : Aggregate.Axes) (d : Params) (N : Bins.Network)
    (z : Bins.Depot) (b : Catalog.Ledger E Tape Register) (P : ℕ) :=
  let y := Aggregate.feed N.g u
  ∃ x, Stored k y z d.2 x ∧ b = ledger k y z d.2 x r.credit r.fee ∧
    P = openingCost r d.2 d.1 z

theorem Bounds.provision (h : Bounds k rev a g r) (ready : Near.Ready s)
    (axes : Aggregate.Admissible s u) {chip : ℕ} (sized : u.2.1 ≤ 2^(chip*k)) (K : ℕ) :
    Catalog.Provision (partitions f i) m s u (catalog k rev a g) (setupParameters f s chip K)
      (Supplied k r u (setupParameters f s chip K)) := by
  intro N z formed stock records
  obtain ⟨x,stored,loaded⟩ := h.loaded (s := chip) (d := (Catalog.extent f s,K))
    stock records (Catalog.threshold formed ready axes) sized
  exact ⟨_,_,⟨x,stored,rfl,rfl⟩,loaded⟩

theorem complete (f rev : Bool) (i k : ℕ)
    (a : Bins.Access E) (g : Bins.Gate E) (picker : Short.Picker E) :
    ∃ u r C, Aggregate.Uniform f i a g u ∧ Bounds k rev a g r ∧ Catalog.GatherBound picker C := by
  obtain ⟨u,p⟩ := Aggregate.uniform f i a g
  obtain ⟨r,b⟩ := uniform_bounds k rev a g
  obtain ⟨C,c⟩ := Catalog.gather_bound picker
  exact ⟨u,r,C,p,b,c⟩

end GMP.Near.Tiny
