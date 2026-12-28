import GMP.Near.Short.Supply

/-!
# Numerical correction shared by both kinds of list

Each user of the table is an original row name. A synthetic
representative may use a different row name at the same vertex
and any ranks with the required comparison outcomes.
-/

namespace GMP.Near.Short

open GMP.Near.Bins

structure Menu where
  width : ℕ
  copies : ℕ
  cuts : Matrix
  positive : ℕ → ℕ → Radix.Key → Prop

def Menu.Equal (U : Menu) (i : ℕ) (r s : Radix.Key) :=
  ∀ j < U.width, let c := U.cuts i j
    axis r c.1 < c.2 ↔ axis s c.1 < c.2

def Menu.Coherent (U : Menu) (z : Depot) :=
  ∀ i < Bins.length z, ∀ l < U.copies, ∀ r : Radix.Key,
    let u := owner (file z) i
    let name := representative z u
    U.Equal name r (record (file z) i).2.2 →
      (U.positive l name r ↔ U.positive l (Bins.row (file z) i) (record (file z) i).2.2)

def Menu.Tests {E : Type} (U : Menu) (s : File) (S : Snapshot E) (g : Gate E) (P : ℕ) :=
  ∀ e, S.valid e → ∀ i < entries s, ∀ l < U.copies, ∀ r : Radix.Key,
    let y := g.call (e,l,owner s i,Bins.row s i,r)
    (y.1 = true ↔ U.positive l (Bins.row s i) r) ∧ y.2 ≤ P

variable {U : Menu} {z : Depot} {c : Cuts} {i j l : ℕ}

structure Ordered (U : Menu) (z : Depot) (c : Cuts) : Prop where
  table : Supplied z U.cuts U.width c
  coherent : U.Coherent z

theorem Menu.Equal.refl (U : Menu) (i r) : U.Equal i r r :=
  fun _ _ => Iff.rfl

theorem Ordered.exact (h : Ordered U z c) (hi : i < Bins.length z)
    (hj : j < U.width) :
    let u := owner (file z) i
    cut c u j = U.cuts (representative z u) j := by
  have ok := h.table.correct.1
  exact (h.table.entry _ (ok.good.fit _ hi) _ hj).trans (ite_eq_left (nonempty ok hi))

theorem Ordered.comparisons (h : Ordered U z c) (hi : i < Bins.length z)
    (a : Agree (z,c) i j) :
    U.Equal (representative z (owner (file z) i)) (record (file z) i).2.2
      (record (file z) j).2.2 := by
  intro t ht
  have eq := h.exact hi ht
  dsimp only at eq ⊢
  rw [← eq]
  exact a.2 t (ht.trans_eq h.table.width.symm)

def accepted (U : Menu) (z : Depot) (l i : ℕ) :=
  U.positive l (Bins.row (file z) i) (record (file z) i).2.2

def Ordered.rule (h : Ordered U z c) : Rule (z,c) where
  copies := U.copies
  accepts := accepted U z
  same := by
    intro l hl i j hi hj a
    have eq : owner (file z) i = owner (file z) j := a.1
    have test := h.comparisons hi a
    refine (h.coherent i hi l hl _ (Menu.Equal.refl _ _ _)).symm.trans ?_
    rw [eq] at test ⊢
    exact h.coherent j hj l hl _ test

theorem Ordered.testing {E : Type} {S : Snapshot E} {g : Gate E} {P : ℕ}
    (h : Ordered U z c) (test : U.Tests (file z) S g P) : Testing h.rule S g P :=
  fun e he l hl i hi => test e he i hi l hl (record (file z) i).2.2

end GMP.Near.Short
