import FastLDMI.Blocking.Pipe.Scalar.StripRows

/-! A zero cursor means no active predecessor. A positive cursor is one more than the last block still needing a test. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

abbrev CursorMap (n : ℕ) := Fin n → ℕ
abbrev Bins (n : ℕ) := ℕ → List (Fin n)

namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

def hit (w : ℕ) (A : Table n K) (live : Fin n → Bool) (k : ℕ) (j : Fin n) :=
   ∃ i, chunkIndex w i = k ∧ live i = true ∧ A j i ≠ 0

def bound (w : ℕ) (A : Table n K) (live : Fin n → Bool) (j : Fin n) (t : ℕ) :=
   ∀ k, hit w A live k j → k < t

def final (w : ℕ) (A : Table n K) (live : Fin n → Bool) (j : Fin n) (t : ℕ) :=
  bound w A live j t ∧ (t = 0 ∨ hit w A live (t-1) j)

theorem test_iff (h : 0 < width) (j : Fin n) :
    tests loc A (rows n width k).value j = true ↔ hit width A loc k j := by
  simp [tests,hit,rows_mem h]

theorem lower (j : Fin n) (b : bound width A loc j (k+1))
    (f : ¬hit width A loc k j) : bound width A loc j k := by
  intro q h
  have := b q h
  exact lt_of_le_of_ne (by omega) (by rintro rfl;exact f h)

def misses : List (Fin n) → List Bool → Result (List (Fin n))
  | [],_ => ⟨[],test1+produce 1⟩
  | _::_,[] => ⟨[],2*test1+produce 1⟩
  | i::is,b::bs =>
    let t := misses is bs
    let c := 2*readNode 2+callWith 2+t.cost+test1+produce 1
    if b then ⟨t.value,c⟩ else ⟨i::t.value,c+push1⟩

@[simp] theorem misses_value (xs : List (Fin n)) (f : Fin n → Bool) :
    (misses xs (xs.map f)).value = xs.filter (fun i => !f i) := by
  induction xs with
  | nil => rfl
  | cons i is ih => cases h : f i <;> simp [misses,h,ih]

theorem misses_cost (xs : List (Fin n)) (bs : List Bool) :
    (misses xs bs).cost ≤ 30*(xs.length+1) := by
  induction xs generalizing bs with
  | nil => simp only [misses];scalar_charges
  | cons i is ih =>
    cases bs with
    | nil => simp only [misses];scalar_charges
    | cons b bs =>
      have := ih bs
      simp only [misses,List.length_cons]
      split <;> scalar_charges

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
