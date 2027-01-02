import NR15.Mouth.Read

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}


namespace Marks
variable (z : Marks p a g χ π h x)
  (e : GridAt (Shear.old x) (Shear.size x) (Shear.cols x) X a (cut p a g))
include z e

theorem steps (k : ℕ) (w : k ≤ Shear.len x) :
    GridAt (Shear.step x k) (Shear.size x) (Shear.cols x) X a
      (fun i => min (Shear.len x-k) (cut p a g i)) := by
  induction k with
  | zero =>
    have y (i) : cut p a g i ≤ Shear.len x := (bounded ..).trans (z.scope.size i)
    simp only [Nat.sub_zero,min_eq_right (y _)]
    exact e
  | succ k ih =>
    have v : Shear.len x - k = slot (Shear.len x) k+1 := by unfold slot;omega
    apply z.single (A:=Shear.step x k) w
    rw [← v]
    exact ih (by omega)

theorem done (d : Shear.Fits x N 4 D) :
    Lists (Shear.applied x) (Shear.size x) (Shear.cols x) X := by
  have b := z.steps e _ le_rfl
  simp only [Nat.sub_self,Nat.zero_min,read_zero] at b
  intro i l j m
  rw [Shear.apply_spec d l m]
  exact b i l j m

end Marks


end NR15.Mouth
