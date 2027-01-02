import NR15.Rim.Turn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}


theorem descend (w : Reads a g s.1) (z : Firm a χ) (f : Closed a g)
    (r₁ : FitsRows χ u)
    (q : GridAt A u b X a (fun i => min d (g i))) :
    GridAt (turn false s u b d A) u b X a (fun i => min (d+1) (g i)) := by
  intro i e j l
  by_cases v : d < g i
  · rw [changed e l ((positive w).mpr v),scalar,ite_eq_right (by decide),w.val,w.id,q _ e _ l]
    dsimp only
    rw [min_eq_left v.le,min_eq_left v,lower]
    dsimp only
    by_cases t : coeff a d i = 0
    · rw [t,zero_mul,zero_mul]
    have m := v.trans_le (f.short _)
    have r := r₁.at_tip z e m t
    have u₁ := f.full i _ v _ (z.toAligned.member m.le)
    rw [q _ r _ l];dsimp only;rw [min_eq_left u₁.le]
  rw [kept e (mt (positive w).mp v),q _ e _ l]
  dsimp only
  rw [min_eq_right (by omega),min_eq_right (by omega)]

theorem read_down (w : Reads a g s.1) (z : Firm a χ) (f : Closed a g)
    (r₁ : FitsRows χ u) (q : Lists A u b X) (m : ∀ i, g i ≤ t) :
    GridAt (down s A u b t) u b X a g := by
  have e (d) : GridAt (down s A u b d) u b X a (fun i => min d (g i)) := by
    induction d with
    | zero => simp only [Nat.zero_min,read_zero];exact q
    | succ d ih => exact descend w z f r₁ ih
  simpa only [min_eq_right (m _)] using e t


end NR15.Rim
