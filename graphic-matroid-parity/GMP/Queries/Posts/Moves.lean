import GMP.Panels.Shift

/-!
# Accounting for a sequence of rectangle updates

The invariant of a partly processed column pair can depend on
the number of levels already recorded. A numerical allowance is
only a proof witness. Taking its least possible value supplies a
potential function for the deterministic transition.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch

variable {S : Type} {n h cap : ℕ} {q : Directory S} {C E : Colors.Catalog q n}
  {u : Front (Fin n)} {b : Commit.Book} {p : Commit.Positions (Fin n)}

structure Ledger (C E : Colors.Catalog q n) (u : Front (Fin n))
    (b : Commit.Book) (p : Commit.Positions (Fin n)) (h cap : ℕ) where
  paid : ℕ → S → ℕ → Prop
  fee : ℕ → ℕ
  amount : ∑ i ∈ Finset.range h, fee i ≤ cap
  beginAt : ∀ s, C.valid u s → paid 0 s (C.credit u s)
  endAt : ∀ s k, paid h s k → E.valid u s ∧ E.credit u s ≤ k
  step : ∀ i < h, ∀ s k, paid i s k →
    let z := q.advance.run (s,Commit.descriptor b p i)
    ∃ j, paid (i+1) z.1 j ∧ z.2+j ≤ k+fee i

variable (l : Ledger C E u b p h cap)

def Ledger.live (i : ℕ) (s : S) := ∃ k, l.paid i s k

noncomputable def Ledger.bank (i : ℕ) (s : S) := by
  classical
  exact if e : l.live i s then Nat.find (show ∃ k, l.paid i s k from e) else 0

theorem Ledger.pays {i : ℕ} {s : S} (e : l.live i s) : l.paid i s (l.bank i s) := by
  classical
  unfold bank
  rw [dite_eq_left e]
  exact Nat.find_spec e

theorem Ledger.least {i k : ℕ} {s : S} (e : l.paid i s k) : l.bank i s ≤ k := by
  classical
  have v : l.live i s := ⟨k,e⟩
  unfold bank
  rw [dite_eq_left v]
  exact Nat.find_min' v e

noncomputable def Ledger.moves : Commit.Moves C E u b p h cap where
  valid := l.live
  credit := l.bank
  fee := l.fee
  amount := l.amount
  beginAt s h := ⟨⟨_,l.beginAt s h⟩,l.least (l.beginAt s h)⟩
  endAt s h := l.endAt s _ (l.pays h)
  step i hi s h := by
    obtain ⟨j,next,bill⟩ := l.step i hi s _ (l.pays h)
    exact ⟨⟨j,next⟩,(Nat.add_le_add_left (l.least next) _).trans bill⟩

end GMP.Queries.Posts
