import GMP.Cluster.Support
import GMP.Reduction.Array.Check

/-!
# Constant-size tuples of boundary candidates

The length parameter here is a natural number fixed in the code.
An expression derivation for each length is an unrolling into the
scalar language. Finding repeated occurrences pays for the comparisons.
-/

namespace GMP.Cluster

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit Finset

def Tuple (A : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => A × Tuple A k

abbrev Names (k : ℕ) := Tuple ℕ k
abbrev Pairs (k : ℕ) := Tuple (ℕ × ℕ) k

namespace Tuple

variable {F A : Type}

theorem scalar (a : Scalar F A) : ∀ k, Scalar F (Tuple A k)
  | 0 => .unit
  | k+1 => .pair a (scalar a k)

def list : (k : ℕ) → Tuple A k → List A
  | 0, _ => []
  | k+1, x => x.1 :: list k x.2

def sum (f : A → Bit) : (k : ℕ) → Tuple A k → Bit
  | 0, _ => 0
  | k+1, x => f x.1 + sum f k x.2

def names : (k : ℕ) → Names k → Finset ℕ
  | 0, _ => ∅
  | k+1, x => insert x.1 (names k x.2)

def seen : (k : ℕ) → Names k → ℕ → Run Bool
  | 0, _, _ => ret false
  | k+1, x, y =>
    Cost.bind (Cost.eq x.1 y) fun b =>
    Cost.bind (seen k x.2 y) fun tail =>
    disj b tail

theorem seen_spec (k : ℕ) (x : Names k) (y : ℕ) :
    ((seen k x y).1 = true ↔ y ∈ names k x) ∧ (seen k x y).2 = 4*k := by
  induction k with
  | zero => simp [seen,names,ret]
  | succ k ih =>
    obtain ⟨test,cost⟩ := ih x.2
    simp only [seen,names,Cost.bind,Cost.eq,disj,Bool.or_eq_true,decide_eq_true_eq,
      test,cost,mem_insert]
    exact ⟨or_congr eq_comm Iff.rfl,by omega⟩

variable [Field F] [DecidableEq F]

theorem exprSeen (k : ℕ) :
    Expr F (fun z : Names k × ℕ => seen k z.1 z.2) := by
  induction k with
  | zero => exact .value .bit (.lit .bit false)
  | succ k ih =>
    unfold seen
    apply letExpr
    · exact .idx .eq (.fst (.fst .arg)) (.snd .arg)
    apply letExpr
    · exact .input (.pair (.snd (.fst (.fst .arg))) (.snd (.fst .arg))) ih
    exact .disj (.snd (.fst .arg)) (.snd .arg)

end Tuple
end GMP.Cluster
