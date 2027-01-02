import NR15.Rim.Pop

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


def rest (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (d : ℕ) (i : Fin n) :=
  min (max d (cut p a g i)) (g i)

theorem layer (v : d < g i) (e : cut p a g i ≤ d) :
    rest p a g d i = d ∧ rest p a g (d+1) i = d+1 := by
  unfold rest;omega

theorem ascend (w : Sight p a χ g t h s) (r₁ : FitsRows χ u)
    (q : GridAt A u b X a (rest p a g (d+1))) :
    GridAt (turn true s u b d A) u b X a (rest p a g d) := by
  intro i e j l
  by_cases y : useRow true s d i.val
  · obtain ⟨v,x⟩ := (negative w).mp y
    have k := layer v x
    have m := v.trans_le (w.scope.frame.short _)
    rw [changed e l y,scalar,ite_eq_left rfl,w.read.val,w.read.id,q _ e _ l,k.1,k.2]
    by_cases f : coeff a d i = 0
    · simp only [lower,f,neg_zero,zero_mul,add_zero]
    have r := r₁.at_tip w.scope.table e m f
    obtain ⟨j₁,j₂⟩ := w.scope.pivot v
    have l₁ := layer j₁ (le_of_not_gt (mt j₂.mp (not_lt_of_ge x)))
    rw [q _ r _ l,l₁.2]
    exact reduce_row w.scope.table.toAligned m _
  rw [kept e y,q _ e _ l]
  rw [negative w] at y
  have o : rest p a g (d+1) i = rest p a g d i := by unfold rest;omega
  rw [o]

theorem read_up (w : Sight p a χ g t h s) (r₁ : FitsRows χ u) (q : GridAt A u b X a g) :
    GridAt (up s A u b t t) u b X a (cut p a g) := by
  have e (k) (l : k ≤ t) : GridAt (up s A u b t k) u b X a (rest p a g (t-k)) := by
    induction k with
    | zero =>
      rw [Nat.sub_zero,show rest p a g t = g by
        ext i;unfold rest;have := w.scope.size i;omega]
      exact q
    | succ k ih =>
      apply ascend w r₁ (A:=up s A u b t k) (d:=Mouth.slot t k)
      rw [show Mouth.slot t k + 1 = t-k by unfold Mouth.slot;omega]
      exact ih (by omega)
  have m := e t le_rfl
  rw [Nat.sub_self,show rest p a g 0 = cut p a g by
    ext i;unfold rest;have := bounded p a g i;omega] at m
  exact m


end NR15.Rim
