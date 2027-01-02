import NR15.Marks.Panel
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Marks

open NR53 NR53.Branched NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Repair.Actual.Middle.Veil
open NR15.Flag NR15.Flag.Tail NR15.Root.Solo.Relaunch
open Finset
open scoped symmDiff Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p n r : ℕ} {S S₀ : Selection r} {u : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {a : Layout p S n} {c : Upper (Fin n)}
  {θ φ : Fin n → Fin n} {Δ : Set (Fin n)} {L : List (Fin n)}
  {J K H Z X Y : Selection p} {x y z w g h d : Mem Bool} {v : Addr}

open NR15.Run
private theorem xor_eq (a b : Bool) : (a ^^ b) = (!decide (a = b)) := by cases a <;> cases b <;> rfl
variable {D : Type} {inp : I → D} {S₁ : I → ℝ} {p₁ : I → ℕ}
  {v₁ : I → Addr} {x₁ y₁ z₁ g₁ d₁ h₁ : I → Mem Bool}

theorem pay_volume (b : Budget S₁) (a : Paid F inp p₁ S₁) (u : ∀ i, (p₁ i:ℝ) ≤ S₁ i)
    (x : Paid F inp x₁ S₁) (y : Paid F inp y₁ S₁) :
    Paid F inp (fun i => volume (p₁ i) (x₁ i) (y₁ i)) S₁ := by
  have r : Fixed F (fun y : (ℕ × Mem Bool × Mem Bool) × ℕ =>
      if y.1.2.1 y.2 ^^ y.1.2.2 y.2 then (1:ℕ) else 0) := by simp_rw [xor_eq]; circuit
  exact (a.pair (x.pair y)).seq (Fixed.left.sumN r _ b u)

theorem pay_eligible (b : Budget S₁) (a : Paid F inp p₁ S₁) (u : ∀ i, (p₁ i:ℝ) ≤ S₁ i)
    (x : Paid F inp x₁ S₁) (y : Paid F inp y₁ S₁) (z : Paid F inp z₁ S₁) :
    Paid F inp (fun i => eligible (p₁ i) (x₁ i) (y₁ i) (z₁ i)) S₁ := by
  have r : Fixed F (fun y : (ℕ × Mem Bool × Mem Bool × Mem Bool) × ℕ =>
      if (y.1.2.1 y.2 ^^ y.1.2.2.1 y.2) && (y.1.2.2.1 y.2 ^^ y.1.2.2.2 y.2)
      then (1:ℕ) else 0) := by simp_rw [xor_eq]; circuit
  exact (a.pair (x.pair (y.pair z))).seq (Fixed.left.sumN r _ b u)


end NR15.Marks
