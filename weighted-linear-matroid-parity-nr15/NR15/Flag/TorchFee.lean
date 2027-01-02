import NR15.Flag.TorchScan
/-! The cost of a target row only charges the operations on
its descendants and one inspection of the directory. -/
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


theorem paid_applyAt {p : ι → Brush F × Mem F} (b : Budget T)
    (e : ∀ i, ((reach (p i).1).1:ℝ) ≤ T i) :
    Paid F p (fun i => applyAt (p i).1 (p i).2) T := by
  have u : Fixed F (fun v : (Brush F × Mem F) × ℕ => ((v.1.1.1,v.1.2),v.2)) := by circuit
  exact pay_emit (a₀:=fun _ => id) (w:=fun x : Brush F × Mem F => downAt (x.1.1,x.2))
    (show Fixed F (fun v : Brush F × Mem F => reach v.1) by circuit)
    Fixed.var.snd (u.seq fixed_downAt) Fixed.var.snd b e

theorem quick_change : Quick F (fun y : Loop F × Mem F => effort y.1) change := by
  have b := Quick.unit (fun y : Loop F × Mem F => effort y.1)
  have u : Fixed F (fun y : Loop F × Mem F => (chalk y.1,y.2)) := by circuit
  have v : Fixed F (fun y : Loop F × Mem F => ink y.1) := by circuit
  have p := (u.paid id b).seq (paid_applyAt b (fun i => by
    change ((reach (chalk i.1)).1:ℝ) ≤ ((effort i.1):ℝ)+1
    unfold effort
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (reach (ink i.1)).1]))
  exact ((v.paid id b).pair p).seq (paid_applyAt b (fun i => by
    change ((reach (ink i.1)).1:ℝ) ≤ ((effort i.1):ℝ)+1
    unfold effort
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (reach (chalk i.1)).1]))

theorem paid_original {w : ι → Want F} (b : Budget T)
    (e : ∀ i, ((total (w i)):ℝ) ≤ T i) : Paid F w (original ∘ w) T :=
  priced_inner (d:=effort) (show Fixed F (fun y : Want F => size y.1) by circuit)
    (show Fixed F (zeroAt (F:=F)) by circuit) quick_change b e

end NR15.Flag.Aux.Torch
