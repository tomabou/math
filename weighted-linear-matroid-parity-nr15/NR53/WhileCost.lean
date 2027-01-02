import NR53.GuardPaid
import NR53.BranchesPaid

/-! An amortized loop over valid executions. The next-state relation needs a program even on arbitrary subfamilies of successful steps. Only input and a public iteration bound are passed to the machine. -/
set_option autoImplicit false
noncomputable section
namespace NR53
variable {F X I : Type} [Field F] [DecidableEq F] {pred₀ : X → Bool}

theorem Paid.whileCost {a out : I → X} {test : I → Bool} {cost rank : I → ℕ}
    (R : I → I → ℕ → Prop)
    (base : ∀ i, test i = false → out i = a i)
    (recurs : ∀ j : {i // test i = true}, ∃ i t, R j.val i t ∧ 1 ≤ t ∧
      rank i < rank j.val ∧ out j.val = out i ∧ t + cost i ≤ cost j.val)
    (check : Fixed F (X:=X) (Y:=Bool) pred₀) (matchTest : ∀ i, pred₀ (a i) = test i)
    (step : ∀ {J : Type} (u v : J → I) (l : J → ℕ), (∀ i, R (u i) (v i) (l i)) →
      Paid F (fun j => a (u j)) (fun j => a (v j)) (fun j => (l j:ℝ))) :
    Paid F (fun j : Σ i : I, {n : ℕ // rank i ≤ n} => (a j.1,j.2.val))
      (fun j => out j.1) (fun j => (cost j.1:ℝ)+1) := by
  choose next fee h using recurs
  let U : I → ℝ := fun i => if t : test i = true then (fee ⟨i,t⟩:ℝ) else 1
  let T : I → ℝ := fun i => (cost i:ℝ)+1
  have hu : Budget U := by
    intro i
    unfold U
    split
    next t => exact_mod_cast (h ⟨i,t⟩).2.1
    exact le_rfl
  have ht (i) : U i ≤ T i := by
    unfold U T
    split
    next t =>
      have e := (h ⟨i,t⟩).2.2.2.2
      dsimp only at e
      exact_mod_cast (show fee ⟨i,t⟩ ≤ cost i+1 by omega)
    simp
  apply Paid.guarded (test:=test) rank next hu ht base
  · intro j
    refine ⟨(h j).2.2.1,(h j).2.2.2.1,?_⟩
    simp only [U,T,dite_eq_left j.property,← add_assoc]
    exact_mod_cast Nat.add_le_add_right (h j).2.2.2.2 1
  · exact (Paid.input.thenFixed check hu).congr matchTest
  · have z := step Subtype.val next fee fun j => (h j).1
    convert z using 1
    funext j
    simp only [U,dite_eq_left j.property]

end NR53
