import NR15.Canvas.Cache

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
variable {H : ι → ℕ}

def masked (x : Grove.Request F) := rectangle x.1.count x.1.width
  (fun i j => if x.1.mask i j then x.1.answers x.2.1 x.2.2 i j else 0)

theorem output_eq (x : Grove.Request F) (d : x.1.Sound) :
    output (placed x) = masked x := by
  funext i j
  change rectangle x.1.count x.1.width _ i j = rectangle x.1.count x.1.width _ i j
  by_cases a : i < x.1.count
  · by_cases b : j < x.1.width
    · rw [rectangle_in _ a b,rectangle_in _ a b]
      exact take_eq d a b
    · simp [rectangle,tab,a,b]
  · simp [rectangle,tab,a]

theorem paid_masked (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (g : ∀ i, Short (z i).1 (H i)) :
    Paid F z (fun i => masked (z i)) (fun i => invoice (z i).1 (H i) s) := by
  let w := fun i => (z i).1
  have c := (Paid.input (a:=z) (F:=F)).pair
    (Paid.input.fst.seq (((paid_tops w).pair (paid_roots w)).mono
      (fun i => small (w i) (H i) s)))
  have u := c.pair (c.seq (pay_fill P hs z g))
  have a (i) : solveCost (w i) (H i) s ≤ invoice (w i) (H i) s :=
    le_add_of_nonneg_right (by positivity)
  have b : Budget (fun i => invoice (w i) (H i) s) :=
    fun i => ((enough w i).trans (small ..)).trans (a i)
  exact ((u.mono a).seq (pay_output g b (fun i => add_le_add_left (small ..) _))).congr
    fun i => output_eq _ (g i).toSound


end NR15.Canvas
