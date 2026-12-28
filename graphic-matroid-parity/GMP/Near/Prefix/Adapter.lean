import GMP.Near.Prefix.Pick

/-!
# Supplying local membership tests to a union graph

The addressing expression selects a list using a copy index
and vertex. Correctness only requires that the indicated list
contains exactly the currently eligible local memberships.
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

structure Locator (E : Type) where
  read : E × Union.Call → Run ℕ
  check : Expr Bit read

variable {E : Type}

def filterAnswer (p : Palette E) (z : ℕ × E × Pair) :=
  Cost.bind ((pickFormula p).run (z.2.1,z.1,z.2.2)) fun i => ret (z.2.1,i)

def locate (b : Backend E) (p : Palette E) (l : Locator E) (v : E × Union.Call) :=
  Cost.bind (l.read v) fun j =>
  Cost.bind (b.get (v.1,j)) fun y => filterAnswer p (v.2.2.2,y)

theorem checkedFilter (p : Palette E) : Checked Bit (filterAnswer p) := by
  have mv : Move Bit (fun v : (ℕ × E × Pair) × ℕ => (v.1.2.1,v.2)) := by certify_cost
  exact .bind (.input (.pair (.fst (.snd .arg)) (.pair (.fst .arg) (.snd (.snd .arg))))
    (pickFormula p).check) (.value mv)

theorem checkedLocate (b : Backend E) (p : Palette E) (l : Locator E) :
    Checked Bit (locate b p l) := by
  have mv : Move Bit (fun v : (E × Union.Call) × ℕ =>
      (v.1.2.2.2,v.1.1,v.2)) := by certify_cost
  exact .bind l.check (.pipe (.input mv (.frame b.checkedGet)) (checkedFilter p))

def adapter (b : Backend E) (p : Palette E) (l : Locator E) : Union.Backend E where
  same := p.ref.compare.run
  checkedSame := p.ref.compare.check
  visit := locate b p l
  checkedVisit := checkedLocate b p l

structure Fits (W : World E) (U : Union.World E) (l : Locator E) : Prop where
  color : W.color = U.color
  valid : W.valid = U.valid
  bank : W.bank = U.bank
  localList : ∀ e, W.valid e → ∀ c, U.Legal c →
    let j := (l.read (e,c)).1
    j < W.count ∧ W.member j = U.selected c.1 c.2.1

def Budget (p : Palette E) (l : Locator E) (M N : ℕ) :=
  (∀ z, (l.read z).2 ≤ M) ∧ (∀ z, ((pickFormula p).run z).2 ≤ N)

theorem budget (p : Palette E) (l : Locator E) : ∃ M N, Budget p l M N := by
  obtain ⟨M,h⟩ := l.check.bounded
  obtain ⟨N,k⟩ := (pickFormula p).bounded
  exact ⟨M,N,h,k⟩

variable {W : World E} {U : Union.World E} {b : Backend E} {p : Palette E}
    {l : Locator E} {M N C : ℕ}

theorem Fits.same (s : Fits W U l) (h : Colors p W U.references U.key) (e)
    (ok : U.valid e) (i j) (hi : i ≤ U.references) (hj : j ≤ U.references)
    (si : 0 < i) (sj : 0 < j) :
    ((adapter b p l).same (e,i,j)).1 = true ↔ U.key i = U.key j := by
  rw [← s.valid] at ok
  exact h.references e ok i j hi hj si sj

theorem Fits.visit (s : Fits W U l) (h : Colors p W U.references U.key)
    (laws : Laws b W C) (bd : Budget p l M N) (e) (ok : U.valid e) (c) (hc : U.Legal c) :
    let z := locate b p l (e,c)
    U.valid z.1.1 ∧ Union.Result (U.At c) z.1.2 ∧
      z.2+U.bank z.1.1 ≤ C+M+N+3+U.bank e := by
  rw [← s.valid] at ok
  obtain ⟨lt,eq⟩ := s.localList e ok c hc
  obtain ⟨valid,answer,time⟩ := laws.get e ok _ lt
  have pick := h.pick_ok valid hc.2.2 lt answer
  unfold Excluding at pick
  rw [eq,s.color] at pick
  have first := bd.1 (e,c)
  let y := b.get (e,(l.read (e,c)).1)
  have last := bd.2 (y.1.1,c.2.2,y.1.2)
  unfold y at last
  simp only [locate,filterAnswer,Cost.bind,(pickFormula p).value,ret,← s.valid,← s.bank]
  exact ⟨valid,pick,by omega⟩

theorem Fits.laws (s : Fits W U l) (h : Colors p W U.references U.key)
    (laws : Laws b W C) (bd : Budget p l M N) :
    Union.Laws (adapter b p l) U (C+M+N+3) :=
  ⟨s.same h,s.visit h laws bd⟩

end GMP.Near.Prefix
