import NR53.Pivots
import Mathlib.Data.Nat.Log

/-! Zero rows retain their positions. Removing the trailing padding
therefore preserves the relation and all the pivot properties. -/
set_option autoImplicit false
namespace NR53.Elim
open Finset
variable {F : Type} [Field F] {d i n w t : ℕ} {X : Grid F}

theorem reduce_blank (B : Table F) (hw : w ≤ t) (hi : i < n)
    (h : ∀ j < t, X i j = 0) :
    ∀ j < t, reduce n w t X B i j = 0 := by
  intro j hj
  rw [reduce,rectangle_in _ hi hj,h j hj]
  have hc (k : Fin n) : coeff n w X B i k.val = 0 := by
    rw [coeff,rectangle_in _ hi k.isLt]
    split
    · exact h _ (lt_of_lt_of_le ‹_› hw)
    · rfl
  simp [dot,hc]

theorem solve_blank [DecidableEq F] (hw : w ≤ t) (hi : i < 2^d)
    (h : ∀ j < t, X i j = 0) :
    ∀ j < t, (solve w t d X).2 i j = 0 := by
  induction d generalizing i X with
  | zero =>
    have he : i = 0 := by simpa using hi
    subst i
    intro j hj
    rw [solve,oneRow]
    simp only [rectangle_in _ (by decide : 0 < 1) hj,h j hj,zero_div,ite_self]
  | succ d ih =>
    rw [pow_succ,Nat.mul_two] at hi
    let n := 2^d
    let A := solve w t d X
    let R := reduce n w t (lower n t X) A
    let B := solve w t d R
    let D := (A.1,reduce n w t A.2 B)
    change ∀ j < t, (stack n t D B).2 i j = 0
    by_cases e : i < n
    · intro j hj
      rw [(stack_top D B e t).2 j hj]
      exact reduce_blank B hw e (ih e h) j hj
    · change i < n+n at hi
      have hk : i-n < n := by omega
      have low : ∀ j < t, lower n t X (i-n) j = 0 := by
        intro j hj
        rw [lower,rectangle_in _ hk hj,Nat.add_sub_of_le (Nat.le_of_not_lt e)]
        exact h j hj
      have red : ∀ j < t, R (i-n) j = 0 := reduce_blank A hw hk low
      have b : ∀ j < t, B.2 (i-n) j = 0 := ih hk red
      intro j hj
      calc
        _ = (stack n t D B).2 (n+(i-n)) j := by rw [Nat.add_sub_of_le (Nat.le_of_not_lt e)]
        _ = _ := ((stack_bottom D B hk t).2 j hj).trans (b j hj)

def depth (n : ℕ) := Nat.clog 2 n

def eliminate [DecidableEq F] (n w t : ℕ) (X : Grid F) :=
  solve w (t+n) (depth n) (rectangle n t X)

theorem padded_rel {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
    (hj : ∀ k, j k < t) :
    Relation n X j c ↔ Relation (2^depth n) (rectangle n t X) j c := by
  have le := Nat.le_pow_clog (by decide : 1 < 2) n
  constructor
  · intro h i hi
    by_cases e : i < n
    · simpa only [rectangle_in _ e (hj _)] using h i e
    · simp [rectangle,tab,e]
  · intro h i hi
    simpa only [rectangle_in _ hi (hj _)] using h i (hi.trans_le le)

theorem eliminate_spec [DecidableEq F] (hw : w ≤ t) (n : ℕ) (X : Grid F) :
    Same n t X (eliminate n w t X).2 ∧ Reduced n w (eliminate n w t X) := by
  have le : n ≤ 2^depth n := Nat.le_pow_clog (by decide) n
  have ht := hw.trans (Nat.le_add_right t n)
  obtain ⟨a,b⟩ := solve_spec (depth n) ht (rectangle n t X)
  refine ⟨?_,fun i hi => b.limit i (hi.trans_le le),
    fun k hk ha i hi => b.pivot k (hk.trans_le le) ha i (hi.trans_le le),
    fun i hi => b.inactive i (hi.trans_le le)⟩
  intro J _ j hj c
  rw [padded_rel hj,a j (fun k => (hj k).trans_le (Nat.le_add_right t n)) c]
  constructor
  · exact fun h i hi => h i (hi.trans_le le)
  · intro h i hi
    by_cases e : i < n
    · exact h i e
    · have blank : ∀ k < t+n, rectangle n t X i k = 0 := by
        intro k _
        simp [rectangle,tab,e]
      exact sum_eq_zero fun k _ => by
        rw [solve_blank ht hi blank (j k) ((hj k).trans_le (Nat.le_add_right t n)),zero_mul]

end NR53.Elim
