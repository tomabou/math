import DetSumPIT
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
Regression checks for the public theorem. In the first case the two
orders are different. Every substitution in the base field gives zero,
but the algorithm returns 0, rejecting the formal identity.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT.Examples
open Algorithm

def mixed (F : Type) [Field F] : Problem 2 2 1 F :=
  (fun j i => decide (j = 0 ∨ i = 0),fun j => (if j = 0 then 1 else -1,0,fun _ => 1))

theorem mixed_eq (F : Type) [Field F] :
    polynomial (mixed F) = MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) := by
  rw [← formal_pad]
  simp [formal,mixed,pad,fill,Matrix.det_fin_two,pencilMatrix,smul_eq_mul,Fin.sum_univ_two]
  ring

example (x : Fin 1 → ZMod 2) : MvPolynomial.eval x (polynomial (mixed (ZMod 2))) = 0 := by
  have e : ∀ t : ZMod 2, t * (t - 1) = 0 := by decide
  simp [mixed_eq,e]

example :
    ∃ (t : Config 2 2) (T : Polynomial ℕ), CorrectData t ∧
      let z := runField (fieldCode t (ZMod 2) 2 1) (mixed (ZMod 2))
      z.value = 0 ∧ z.steps ≤ T.eval 3 := by
  have h : polynomial (mixed (ZMod 2)) ≠ 0 := by
    rw [mixed_eq]
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) ?_
    intro bad
    simpa using congrArg (MvPolynomial.eval (0 : Fin 1 → ZMod 2)) bad
  have ok : ValidInput 2 (mixed (ZMod 2)) := by
    intro j i
    exact (subRank _ _ _).trans (Matrix.rank_le_width _)
  obtain ⟨t,_,T,_,_,_,cfg,rfl,_,_,_,run,_⟩ := fixed_sum_pit 2 2
  obtain ⟨z,⟨e,time,_,correct⟩,_⟩ := run (ZMod 2) 2 1 (mixed (ZMod 2))
  refine ⟨t,T,cfg,?_⟩
  rw [e]
  exact ⟨(correct ok).trans (if_neg h),(Nat.le_add_left _ _).trans time⟩

example {F : Type} [Field F] {n m d : ℕ} {t : Config 0 d}
    (cfg : CorrectData t) (p : Problem 0 m n F) :
    (runField (fieldCode t F m n) p).value = 1 := by
  rw [field_correct cfg (fun j => Fin.elim0 j)]
  simp [polynomial]

example {F : Type} [Field F] {n m d : ℕ} {t : Config 2 d}
    (cfg : CorrectData t) {a : Input m m n F} (ha : Valid d a) (c : F) :
    let p : Batch 2 m n F := fun j => (if j = 0 then c else -c, a)
    (runField (fieldCode t F m n) (full p)).value = 1 := by
  intro p
  have valid : Admissible d p := fun _ => ha
  rw [field_correct cfg (valid_full valid),polynomial_full]
  simp [formal,p,Fin.sum_univ_two]

/-- Unbounded rational input precision, two empty determinants, and one
time polynomial independent of the number of bits in the weights. -/
def emptyPair (n : ℕ) (c : ℚ) : Batch 2 0 n ℚ :=
  fun j => (if j = 0 then c else -c,0,fun _ => 0)

example :
    ∃ (t : Config 2 0) (T B : Polynomial ℕ), CorrectData t ∧
      ∀ (n : ℕ) (c : ℚ),
        let z := (ratCode t 0 n).run (full (emptyPair n c))
        z.value = 1 ∧ z.steps ≤ T.eval n ∧
          BitBound (ratBits c) z (B.eval (n+ratBits c)) := by
  obtain ⟨t,_,T,B,_,_,cfg,_,rfl,_,_,_,run⟩ := fixed_sum_pit 2 0
  refine ⟨t,T,B,cfg,fun n c => ?_⟩
  have valid : Admissible 0 (emptyPair n c) := by
    intro j i
    exact (Matrix.rank_zero).le
  have bits : BatchBits (ratBits c) (emptyPair n c) := by
    intro j
    refine ⟨?_,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
    simp only [emptyPair]
    split <;> simp [ratBits]
  have hz : polynomial (full (emptyPair n c)) = 0 := by
    rw [polynomial_full]
    simp [formal,emptyPair,Fin.sum_univ_two]
  obtain ⟨z,⟨e,time,_,ok,_,size⟩,_⟩ := run 0 n (full (emptyPair n c))
  rw [e]
  refine ⟨(ok (valid_full valid)).trans (if_pos hz),?_,?_⟩
  · simpa only [Nat.zero_add] using (Nat.le_add_left _ _).trans time
  · simpa only [Nat.zero_add] using size (ratBits c) bits

end BoundedRank.PIT.Examples
