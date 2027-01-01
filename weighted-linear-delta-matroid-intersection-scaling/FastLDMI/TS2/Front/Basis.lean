import FastLDMI.TS2.Buckets.Sort
import FastLDMI.TS2.Strip.Split
import FastLDMI.MM.Main

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

abbrev Node (V K : Type) (n : ℕ) := V × (Fin n → K)
abbrev Picks (V K : Type) (n : ℕ) := List (Node V K n)

def Sees (w : V → ℕ) (A : Matrix V (Fin n) K) (L M : List V) :=
  ∀ q, ∀ i ∈ L, A i ⬝ᵥ q ≠ 0 → ∃ j ∈ M, A j ⬝ᵥ q ≠ 0 ∧ w i ≤ w j

theorem Sees.trans {N : List V} (x : Sees w A L M) (y : Sees w A M N) : Sees w A L N := by
  intro q i m h
  obtain ⟨j,t,u,a⟩ := x q _ m h
  obtain ⟨k,v,p,b⟩ := y q _ t u
  exact ⟨k,v,p,a.trans b⟩

theorem Sees.prepend (x : Sees w A L M) (T : List V) : Sees w A (T++L) (T++M) := by
  intro q i m h
  rcases List.mem_append.mp m with o|o
  · exact ⟨i,List.mem_append_left _ o,h,le_rfl⟩
  obtain ⟨j,t,u,a⟩ := x q _ o h
  exact ⟨j,List.mem_append_right _ t,u,a⟩

structure Basis (w : V → ℕ) (A : Matrix V (Fin n) K) (L : List V)
    (P : Picks V K n) : Prop where
  earlier : (P.map Prod.fst).Sublist L
  count : P.length ≤ n
  dual : ∀ p ∈ P, ∀ q ∈ P, A p.1 ⬝ᵥ q.2 = if p.1 = q.1 then 1 else 0
  test : Sees w A L (P.map Prod.fst)

variable {P Q : Picks V K n}

theorem Basis.empty (w : V → ℕ) (A : Matrix V (Fin n) K) :
    Basis w A [] [] := by constructor <;> simp [Sees]

theorem Basis.combine (u : Basis w A L P) (v : Basis w A (M ++ P.map Prod.fst) Q) :
    Basis w A (M++L) Q :=
  ⟨v.earlier.trans (u.earlier.append_left M),v.count,v.dual,(u.test.prepend M).trans v.test⟩

theorem sees_prior {T : Rect K m n} {g : Flags m} (z : RowBasis T g)
    {i : Fin m} {q : Fin n → K} (r : T i ⬝ᵥ q ≠ 0) :
    ∃ j, g j = true ∧ j ≤ i ∧ T j ⬝ᵥ q ≠ 0 := by
  obtain ⟨b,o,t,e⟩ := z.prefixSpan i
  by_contra! h
  apply r
  simp only [dotProduct,←e,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp only [mul_assoc,←mul_sum]
  cases a : g j with
  | false => exact mul_eq_zero_of_left (o j a) _
  | true =>
    by_cases v : j ≤ i
    · exact mul_eq_zero_of_right _ (h j a v)
    exact mul_eq_zero_of_left (t j (lt_of_not_ge v)) _

end Front

end
end FastLDMI.TS2
