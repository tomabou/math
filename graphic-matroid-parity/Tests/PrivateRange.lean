import GMP.Hues.Private

/-!
# Range of the sparse directory of private classes

The charged pass computes the least valid capacity. The bound below
covers every metadata row, including blanks, and both potential queries.
A query can exceed the measured capacity when its class is absent.
-/

namespace GMP.Hues.Private.RangeChecks

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart GMP.Shell.Meta

theorem least (a : Data) (b : ℕ) :
    (measure a).1.2 ≤ b ↔ Covers a a.size b := by
  constructor
  · intro u
    obtain ⟨_,h⟩ := measure_spec
    exact fun i j => lt_of_lt_of_le ((h a).2.1 i j) u
  intro ok
  obtain ⟨d,bound⟩ := indexCode.bounded
  let P := fun (_ : ℕ) (z : Data × ℕ) => z.1 = a ∧ z.2 ≤ b
  have move : ∀ i < a.size, ∀ y, P i y → P (i+1) (mark (i,y)).1 ∧
      (mark (i,y)).2 ≤ d+7 := by
    rintro i hi ⟨s,c⟩ ⟨eq,small⟩
    change s = a at eq
    change c ≤ b at small
    subst s
    have cost := bound (a,i)
    have cap := ok i hi
    simp only [P,mark,Cost.bind,Cost.add,Cost.lt,branch,indexCode.value,decide_eq_true_eq]
    split
    · exact ⟨⟨rfl,cap⟩,by simp only [ret]; omega⟩
    · exact ⟨⟨rfl,small⟩,by simp only [ret]; omega⟩
  exact (pass_spec P (show P 0 (a,0) from ⟨rfl,Nat.zero_le _⟩) move).1.2

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {r y : Row n m} {u : Front (Row n m)}
  {B : h.Bag} {sel : ℕ} {ban : Classes.Ban}

def space (n m k : ℕ) := 2 * (k + numRows n m + 2)^2

private theorem small {a c : ℕ} {b : Bool}
    (s : a ≤ k+1) (t : c ≤ numRows n m) :
    address (a,b,c) < space n m k := by
  have q : square a c < square 0 (k + numRows n m + 2) := square_lt (by omega)
  simp only [square,Nat.zero_add,Nat.add_zero] at q
  simp only [space,pow_two,address,square]
  split <;> omega

theorem installed (h : FrozenChart G s t k a) (r : Row n m) :
    indexAt (h.pack.1.1,r.val) < space n m k := by
  rw [indexAt,header h r]
  refine small (h.rank_bound r) ?_
  by_cases on : h.allocatedRow r
  · exact h.crest_limit on
  rw [crest,h.empty_word on]
  change 0+1 ≤ numRows n m
  exact Nat.zero_lt_of_lt r.isLt

theorem capacity (h : FrozenChart G s t k a) :
    (measure h.pack.1.1).1.2 ≤ space n m k := by
  apply (least _ _).mpr
  intro i hi
  rw [h.row_count] at hi
  exact installed h ⟨i,hi⟩

theorem requests (msg : B.Inquiry true u r y sel ban) (b : Bool) :
    let p : Request := (h.rank r-1,b,B.filterAt r y sel b,ban)
    address (first p) < space n m k ∧ address (second p) < space n m k := by
  have l := (Nat.sub_le (h.rank r) 1).trans (h.rank_bound r)
  exact ⟨small l (msg.budget b).1,small l (msg.budget b).2⟩

end GMP.Hues.Private.RangeChecks
