import FastLDMI.Execution.Expression.Keys

/-! Decode a contiguous address with a comparison and one subtraction on the right arm. Dispatch evaluates only the arm selected by the returned tag. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryUnpack (x : Fin (m+n)) : Evaluation (Fin m ⊕ Fin n) :=
  if h : x.val < m then
    ⟨.inl ⟨x.val,h⟩,[.load,.compare,.tag]⟩
  else
    ⟨.inr ⟨x.val-m,by omega⟩,[.load,.compare,.arithmetic,.tag]⟩

theorem entryUnpack_exact (x : Fin (m+n)) :
    (entryUnpack x).Emits ((finSumFinEquiv (m:=m) (n:=n)).symm x) (unpackTicks x) := by
  constructor
  · apply (finSumFinEquiv (m:=m) (n:=n)).injective
    rw [Equiv.apply_symm_apply]
    unfold entryUnpack
    split
    · rfl
    · apply Fin.ext
      change m + (x.val - m) = x.val
      omega
  unfold entryUnpack unpackTicks
  split <;> rfl

def entryEither (p : Evaluation (A ⊕ B)) (q : A → Evaluation C)
    (r : B → Evaluation C) : Evaluation C :=
  let z := Sum.elim q r p.value
  ⟨z.value,p.events ++ [.tag,.branch,.load,.jump] ++ z.events⟩

theorem entryEither_exact {p : Evaluation (A ⊕ B)} {q : A → Evaluation C}
    {r : B → Evaluation C} {x : A ⊕ B} {u : A → C} {v : B → C}
    {s : A → ℕ} {t : B → ℕ}
    (e : p.Emits x k) (a : ∀ i, (q i).Emits (u i) (s i))
    (b : ∀ i, (r i).Emits (v i) (t i)) :
    (entryEither p q r).Emits (Sum.elim u v x) (k + 4 + Sum.elim s t x) := by
  cases x <;> simp [Emits,entryEither,e.1,e.2,fun i => (a i).1,fun i => (a i).2,
    fun i => (b i).1,fun i => (b i).2] <;> omega

end FastLDMI.Steps
