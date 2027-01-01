import FastLDMI.Window.Signal
import FastLDMI.Window.Source

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

/-! # Copying a star for the alternating path test -/

abbrev twins (d : Finset V) := d.disjSum d

abbrev place (D : Data V K) (u : V → K) := u ∘ pointer D.hub

abbrev table (D : Data V K) := D.B.submatrix (pointer D.hub) (pointer D.hub)

omit [Fintype V] [DecidableEq V] in
theorem table_alt (a : Alt D.B) : Alt (table D) :=
  ⟨fun _ => a.diag _,fun _ _ => a.skew _ _⟩

theorem route (D : Data V K) (d : Finset V) (f g : V → K) :
    Wires (table D) (twins d) (place D f) (place D g) ↔ Complete (duplicate D.hub D.B f g) d := by
  have eq : house (table D) (place D f) (place D g) = duplicate D.hub D.B f g := by
    funext i j; rcases i with (_|_)|i <;> rcases j with (_|_)|j <;> rfl
  rw [wires_iff,eq]; rfl

omit [Fintype V] in
theorem double_union (d e : Finset V) : twins (d ∪ e) = twins d ∪ twins e := by
  ext t; cases t <;> simp [twins]

omit [Fintype V] [DecidableEq V] in
theorem pointer_mem {x : V ⊕ V} (h : ∀ i ∈ d, i ∈ P ∧ D.hub i ∈ P)
    (x' : x ∈ twins d) : pointer D.hub x ∈ P := by
  rcases x with j|j
  · exact (h _ (by simpa [twins] using x')).2
  exact (h _ (by simpa [twins] using x')).1

omit [DecidableEq V] in
theorem dot_blank (f r : V → K)
    (p : Supp d r) (z : ∀ i ∈ d, f i = 0) : f ⬝ᵥ r = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases e : i ∈ d
  · rw [z _ e,zero_mul]
  rw [p _ e,mul_zero]

end
end FastLDMI.Gliding
