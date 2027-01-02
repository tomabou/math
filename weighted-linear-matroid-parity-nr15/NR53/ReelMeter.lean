import NR53.ReelFold

/-! An amortized fold with a nonnegative cumulative cost on the suffix. The cost can count both inspected and newly emitted entries. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}

def spent (p : ∀ i, List (D i) → ℕ) (j : Place l) : ℝ :=
  (p j.1 (current j :: back j) : ℝ) - p j.1 (back j)

theorem metered (h : Budget T) (p : ∀ i, List (D i) → ℕ)
    (low : ∀ j : Place l, 1 ≤ spent p j)
    (k : ℕ) (total : ∀ i, (p i (l i):ℝ) ≤ k*T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (start : Paid F a (fun i => r i []) T)
    (step : Paid F (fun j : Place l => (a j.1,f j.1 (current j),r j.1 (back j)))
      (fun j => r j.1 (current j :: back j)) (spent p)) :
    Paid F a (fun i => r i (l i)) T := by
  let c := fun i j => (p i (suffix (l i) j):ℝ)
  let w := fun i j => c i (j+1) - c i j
  have e (j : Place l) : w j.1 j.2.val = spent p j := by
    unfold w c
    rw [suffix_step _ (pos j)]
    rfl
  apply fold (U := w) h (fun i m b => (e ⟨i,⟨m,b⟩⟩).symm ▸ low ⟨i,⟨m,b⟩⟩) k _ data start
    (step.mono (fun j => (e j).ge))
  intro i
  unfold w
  rw [sum_range_sub]
  exact (sub_le_self _ (show 0 ≤ c i 0 by unfold c; positivity)).trans
    (by simpa only [c,suffix_full] using total i)

end NR53.Reel
