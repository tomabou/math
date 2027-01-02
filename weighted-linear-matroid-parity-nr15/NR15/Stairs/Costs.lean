import NR15.Stairs.Push
import NR15.Root.MdTransit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR15.Root.Cargo NR15.Run
variable {ι : Type*} {T : ι → ℝ}

abbrev Wheel (F : Type) := ℕ × ℕ × Deck F × Maps

theorem paid_spin (x : ι → Wheel F) (b : Budget T) (w : ∀ i, ((x i).1 : ℝ) ≤ T i) :
    Paid F x (fun i => spin (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2) T := by
  have s : Fixed F (fun a : Wheel F => (a.1, (a.2.2.1 a.2.1).1.1,
      (a.2.2.1 a.2.1).1.2, a.2.2.2)) := by circuit
  have z := (s.paid x b).seq (paid_compose _ _ _ _ _ b w)
  have y : Fixed F (fun a : Wheel F × Maps =>
      store a.1.2.2.1 a.1.2.1 (a.2,(a.1.2.2.1 a.1.2.1).2)) := by circuit
  exact (Paid.input.pair z).thenFixed y b

theorem fixed_deposit : Fixed F (fun x : ℕ × Deck F × Maps × Box F =>
    deposit x.1 x.2.1 x.2.2.1 x.2.2.2) := by unfold deposit;circuit


end NR15.Stairs
