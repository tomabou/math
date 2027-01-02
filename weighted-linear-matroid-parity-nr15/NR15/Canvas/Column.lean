import NR15.Canvas.Cells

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

theorem rows (z : Short w h) :
    ∑ i ∈ range w.count, rowCost w h i ≤ w.overhead + (w.width:ℝ) * h * reach w h := by
  unfold rowCost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← sum_mul]
  apply add_le_add
  · rw [overhead]
    gcongr <;> simp
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast z.volume

theorem pay_row (d : ∀ a, Short (z a).1 (H a)) (i : ι → ℕ)
    (u : ∀ a, i a < (z a).1.count) :
    Paid F (fun a => (placed (z a),i a))
      (fun a => tab 0 (z a).1.width (take (placed (z a)) (i a)))
      (fun a => rowCost (z a).1 (H a) (i a)) := by
  let n := fun a => (z a).1.width
  have b : Budget (fun a => rowCost (z a).1 (H a) (i a)) := fun _ => row_min ..
  refine Paid.sumTab (n:=n) (U:=fun a => fieldCost (z a).1 (H a) (i a))
    (f:=fun a => take (placed (z a)) (i a)) b (fun _ _ _ => field_min ..) 1
    (fun a => by rw [Nat.cast_one,one_mul];exact fields ..)
    Paid.input.fst.fst.fst.fst.fst.snd ((Fixed.lit 0).paid _ b) ?_
  exact pay_cell (z:=fun a : Tick n => z a.1) (fun a => d a.1) (fun a => i a.1)
    (fun a => a.2.val) (fun a => u a.1)

theorem pay_output (d : ∀ a, Short (z a).1 (H a)) (b : Budget T)
    (v : ∀ a, (z a).1.overhead + ((z a).1.width:ℝ) * H a * reach (z a).1 (H a) ≤ T a) :
    Paid F (fun a => placed (z a)) (fun a => output (placed (z a))) T := by
  let n := fun a => (z a).1.count
  refine Paid.sumTab (n:=n) (U:=fun a => rowCost (z a).1 (H a))
    (f:=fun a i => tab 0 (z a).1.width (take (placed (z a)) i)) b (fun _ _ _ => row_min ..) 1
    (fun a => by rw [Nat.cast_one,one_mul]; exact (rows (d a)).trans (v a))
    Paid.input.fst.fst.fst.fst.fst ((Fixed.lit 0).empty.paid _ b) ?_
  exact pay_row (z:=fun a : Tick n => z a.1) (fun a => d a.1) (fun a => a.2.val)
    (fun a => a.2.isLt)


end NR15.Canvas
