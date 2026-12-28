import GMP.Near.Catalog.Discard

/-!
# Contract restricted to the rectangle actually requested

The direct predicate can be specialized to the query rectangle.
All rows of a dispatched vertex belong to it. Its service need
not decide any other row.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short

variable {k : ℕ} {E D T H Q : Type} {s : Source k} {q : Near.Row k}
    {b : Ledger E T H} {S : Snapshot E} {U : Menu} {d : Cuts}
    {l : Local E D T H Q} {x : Q} {g : Graph} {P : ℕ → Prop} {e : E} {c : Choice}

def Within (s : Source k) (q : Near.Row k) (g : Graph) (u : ℕ) :=
  ∀ i, contains g u i → i < s.2.2.size ∧ (Near.row s i).1 = q.1

def Direct (l : Local E D T H Q) (b : Ledger E T H) (U : Menu) (d : Cuts)
    (S : Snapshot E) (e : E) (x : Q) (c : Choice) (s : Source k) (q : Near.Row k)
    (g : Graph) (P : ℕ → Prop) :=
  ∀ r : Aggregate.Entry, Cluster.Valid (count g) r.1 → small g r.1 = true →
    Within s q g r.1 → ∀ v, b.valid U d S v →
      let y := l.small.call ((((c,x),e),r),v)
      b.valid U d S y.1.1 ∧ Union.Result (scope g (eligible S c.2 P) r.1) y.1.2 ∧
        y.2+b.credit y.1.1 ≤ b.credit v+b.fee

theorem Direct.issued (h : Direct l b U d S e x c s q g P)
    {a : Reply} {f : Bool} (answer : Answer f s g q a) :
    (b.side U d S x).Law l.small e a c g (eligible S c.2 P) := by
  intro r seen sm v valid
  have rect : Within s q g r.1 := by
    intro i hi
    obtain ⟨lt,eq,_⟩ := answer.sound _ _ seen _ hi
    exact ⟨lt,eq⟩
  obtain ⟨a,y,t⟩ := h r (answer.valid _ _ seen) sm rect v valid
  exact ⟨a,y,t.trans (Nat.le_add_right _ _)⟩

private theorem noPeak (n m a : ℕ) (h : n ≤ m + (if a = 0 then 0 else 0)) : n ≤ m := by
  by_cases ha : a = 0 <;> simpa [ha] using h

theorem within_of_direct {R : ℕ → Prop}
    (h : DirectLaw (b.side U d S x) l.small e c g (eligible S c.2 R))
    (eq : ∀ i < s.2.2.size, (Near.row s i).1 = q.1 → available S c.2 i → (R i ↔ P i)) :
    Direct l b U d S e x c s q g P := by
  intro r hr sm rect v valid
  obtain ⟨a,y,t⟩ := h r hr sm v valid
  have same : scope g (eligible S c.2 R) r.1 = scope g (eligible S c.2 P) r.1 := by
    ext i
    constructor
    · rintro ⟨m,yes,ok⟩
      exact ⟨m,(eq i (rect i m).1 (rect i m).2 ok).mp yes,ok⟩
    rintro ⟨m,yes,ok⟩
    exact ⟨m,(eq i (rect i m).1 (rect i m).2 ok).mpr yes,ok⟩
  rw [same] at y
  simp only [Ledger.side] at t
  exact ⟨a,y,noPeak _ _ _ t⟩

end GMP.Near.Catalog
