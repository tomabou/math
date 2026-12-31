import NR53.ReelRemap

/-! A canonical ordered list of the indices of a vector, produced by a scalar tabulation loop. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

def indices (n : ℕ) : Data ℕ := (n,tab 0 n (fun i => n-1-i))
theorem indices_eq (n : ℕ) : indices n = image 0 id (List.range n) := by
  apply Prod.ext
  · simp [indices]
  funext i
  simp only [indices]
  by_cases h : i < n
  · have b : i < (List.range n).reverse.length := by simpa
    rw [tab_in _ _ h,reverse_at b,List.getElem_reverse]
    simp
  · rw [tab_out _ _ (Nat.le_of_not_lt h)]
    simp [image,List.getElem?_eq_none (show (List.range n).reverse.length ≤ i by simp;omega)]

theorem paid_indices {n : I → ℕ} (h : Budget T) (cap : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F n (fun i => indices (n i)) T :=
  Paid.input.pair (Fixed.var.payTab (.num 0)
    ((Fixed.var.fst.dec (.num 1)).dec Fixed.var.snd) _ h cap)

theorem paid_range {n : I → ℕ} (h : Budget T) (cap : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F n (fun i => image 0 id (List.range (n i))) T :=
  (paid_indices h cap).congr (fun i => indices_eq (n i))

end NR53.Reel
