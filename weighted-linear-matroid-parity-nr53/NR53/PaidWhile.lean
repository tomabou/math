import NR53.GuardPaid
import NR53.BranchesPaid

/-! An existential state relation for bounded loops. The numerical successor is fixed by the program even when its specification carries implicit data. -/
set_option autoImplicit false
noncomputable section
namespace NR53

variable {F X : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

variable {a out : I → X} {U : I → ℝ} {g : I → Bool} {n : I → ℕ}

theorem Paid.runWhile (rank : I → ℕ) (cap : ∀ i, rank i ≤ n i)
    (hu : Budget U) (ht : ∀ i, U i ≤ T i)
    (base : ∀ i, g i = false → out i = a i)
    (bound : Paid F a n T) (check : Paid F a g U)
    (act : {i // g i = true} → X)
    (recurs : ∀ j : {i // g i = true}, ∃ i, rank i < rank j.val ∧ out j.val = out i ∧
      act j = a i ∧ U j.val + T i ≤ T j.val)
    (step : Paid F (fun j => a j.val) act (fun j => U j.val)) :
    Paid F a out T := by
  choose next h using recurs
  have u := Paid.guarded rank next hu ht base
    (fun j => ⟨(h j).1,(h j).2.1,(h j).2.2.2⟩) check
    (step.congr (fun j => (h j).2.2.1))
  exact (Paid.input.pair bound).seq (u.pull fun i => ⟨i,_,cap i⟩)

theorem Paid.ifTrue {g : I → Bool} {y z : I → X} {Y : Type} {x : I → Y}
    (h : Budget T) (q : Paid F x g T) (l : Paid F x y T) (r : Paid F x z T) :
    Paid F x (fun i => if g i then y i else z i) T := by
  apply Paid.split h q
  · exact (l.pull Subtype.val).congr (fun i => by rw [ite_eq_left i.property])
  · exact (r.pull Subtype.val).congr (fun i => by rw [ite_eq_right i.property])

end NR53
