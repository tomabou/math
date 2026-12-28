import GMP.Structures.Generate

/-!
# Tabulation by a stateful generator

The output and the generator's new state are specified for every
prefix of the very same loop.
-/

namespace GMP.Search.Tables

open GMP.Cost GMP.Reduction.ArrayCode GMP.Structures.Generation

variable {A E : Type} {n c : ℕ} {p : Generator E A} {x : ℕ → E} {g : ℕ → A}

def Stepped (p : Generator E A) (x : ℕ → E) (n : ℕ) (g : ℕ → A) (c : ℕ) :=
  ∀ i < n, (p (x i,i)).1 = (x (i+1),g i) ∧ (p (x i,i)).2 ≤ c

theorem Stepped.spec (a : Stepped p x n g c) (b : A) :
    let z := fill p b (n,x 0)
    z.1.1 = x n ∧ Reads z.1.2 n g ∧ z.2 ≤ 3+n*(c+7) := by
  let P := fun i (s : State E A) =>
    s.1 = (n,x i) ∧ s.2.size = n ∧ ∀ j < i, s.2[j]? = some (g j)
  have init : P 0 ((n,x 0),Array.replicate n b) := by simp [P]
  have step (i) (hi : i < n) (s : State E A) (old : P i s) :
      P (i+1) (writeAt p i s).1 ∧ (writeAt p i s).2 ≤ c+2 := by
    obtain ⟨eq,l⟩ := a i hi
    simp only [writeAt,Cost.bind,frame,Cost.edit,Cost.write,old.1,eq]
    refine ⟨⟨rfl,by simp [old.2.1],?_⟩,by omega⟩
    intro j hj
    dsimp only
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · simpa [ne_of_gt h] using old.2.2 j h
    · simp [old.2.1,hi]
  obtain ⟨ok,tm⟩ := loop_bound P init step
  refine ⟨congrArg Prod.snd ok.1,ok.2,?_⟩
  simp only [fill,Cost.bind,extend,alloc]
  ring_nf at tm ⊢
  omega

end GMP.Search.Tables

