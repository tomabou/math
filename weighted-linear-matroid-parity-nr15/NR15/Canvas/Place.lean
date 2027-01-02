import NR15.Canvas.Products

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

theorem piece_min (s : ℝ) (w : Grove) (t : ℕ) : (w.count:ℝ)+1 ≤ pieceCost s w t :=
  le_add_of_nonneg_left (zero_le_one.trans
    ((Strip.enough (fun _ : Unit => w.piece t) ()).trans (flat ..)))

theorem paid_piece (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (t : ι → ℕ) (g : ∀ i, t i < (z i).1.roots.1) :
    Paid F (fun i => (load (z i),t i))
      (fun i => emit ((z i).1.piece (t i)) (z i).2.1 (z i).2.2)
      (fun i => pieceCost s (z i).1 (t i)) := by
  have a := fun i => piece_min s (z i).1 (t i)
  have b : Budget (fun i => pieceCost s (z i).1 (t i)) :=
    fun i => (le_add_of_nonneg_left (by positivity)).trans (a i)
  exact (paid_call z t b (fun i => (le_add_of_nonneg_right zero_le_one).trans (a i))).seq
    ((pay_emit P hs (fun i => call (z i) (t i)) (fun i => nonempty (g i))).mono
      fun i => le_add_of_nonneg_right (by positivity))


end NR15.Canvas
