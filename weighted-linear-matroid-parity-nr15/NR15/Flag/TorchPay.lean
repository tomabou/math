import NR15.Flag.TorchGrid
/-! Payment for the full reverse trial pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}


theorem paid_extract {u : ι → Target F × Mem F} (b : Budget T)
    (w : ∀ i, ((seats (selected (u i).1)).1:ℝ) ≤ T i) :
    Paid F u (extract ∘ u) T :=
  pay_emit (a₀:=fun v : Target F × Mem F => v.1.1.2)
    (w:=fun v : Target F × Mem F => v.2)
    (show Fixed F (fun v : Target F × Mem F => seats (selected v.1)) by circuit)
    (Fixed.var.fst.fst.fst.snd.get Fixed.var.snd) (Fixed.var.fst.snd.get Fixed.var.snd)
    (show Fixed F (fun _ : Target F × Mem F => fun _ : ℕ => (0:F)) by circuit) b w

theorem quick_seed : Quick F width (seed (F:=F)) := by
  have b := Quick.unit (width (F:=F))
  have v := (show Fixed F (wantAt (F:=F)) by circuit).paid id b
  have u := v.seq (paid_original b (fun i => by
    simp only [id_eq,width,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) (seats (selected i)).1]))
  exact (Paid.input.pair u).seq (paid_extract b (fun i => by
    simp only [id_eq,width,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) (total (wantAt i))]))

theorem paid_grid {u : ι → Bulk F} (b : Budget T)
    (w : ∀ i, ((work (u i)):ℝ) ≤ T i) : Paid F u (grid ∘ u) T :=
  paid_table (show Fixed F (fun v : Bulk F => 2*size v.1) by circuit)
    (show Fixed F (fun _ : Bulk F => fun _ : ℕ => (0:F)) by circuit) quick_seed b w

end NR15.Flag.Aux.Torch
