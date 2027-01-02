import NR15.Mouth.Chief
import NR15.Shear.Short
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

def face (a : Deck F n) (π : Fin n → ℤ) (h : Fin n) (d : ℕ) (i : Fin n) :=
  base a π d i + depot a d h

def reads (a : Deck F n) (π : Fin n → ℤ) (h : Fin n) (c : Fin n → ℕ) :
    ℕ → Fin n → ℤ
  | 0 => face a π h 0
  | d+1 => fun i => if d < c i then face a π h d i else reads a π h c d i

def key (a : Deck F n) (π : Fin n → ℤ) (h : Fin n) (d : ℕ) :=
  face a π h d (tip a d h)

namespace Scope
variable (w : Scope p a χ g t) (z : Chief p a g h)
include w z

theorem shifted (e : d+1 < cut p a g i) (m₀ : tip a (d+1) i ≠ i) :
    face a π h (d+1) i = face a π h d i := by
  have u₁ := e.trans_le ((bounded ..).trans (w.frame.short _))
  have u₂ := (e.trans_le (z i)).trans_le ((bounded ..).trans (w.frame.short _))
  have g := (cell_base (π:=π) w.table.sums u₁).2 m₀
  have k := (cell_base (π:=π) w.table.sums u₂).1
  have j := (w.table.span i _ u₁.le _ (w.anchor z e)).1
  rw [face,face,g,k,j]
  omega

theorem steady (u₁ : d < cut p a g i → tip a d i ≠ i) :
    reads a π h (cut p a g) (d+1) i = reads a π h (cut p a g) d i := by
  rw [reads];dsimp only
  split
  next u =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [reads];dsimp only;rw [ite_eq_left (Nat.lt_of_succ_lt u)]
      exact w.shifted z u (u₁ u)
  rfl

theorem exact_key (q : Bright a π χ g) (e : d < cut p a g i)
    (m₀ : coeff a d i ≠ 0) :
    reads a π h (cut p a g) (d+1) i = key a π h d := by
  rw [reads];dsimp only;rw [ite_eq_left e,key,face,face,← w.unique e (e.trans_le (z i)),
    (q i d (e.trans_le (bounded ..)) m₀).1]

end Scope

def FitsRows (χ : Fin n → Bool) (u : ℕ) :=
  u ≤ n ∧ ∀ i j : Fin n, χ i = χ j → i.val < u → j.val < u

theorem FitsRows.at_tip (b₀ : FitsRows χ u) (s₀ : Firm a χ) (e : i.val < u)
    (l₁ : d < high a i) (m₀ : coeff a d i ≠ 0) : (tip a d i).val < u :=
  b₀.2 i _ (s₀.color _ _ l₁ m₀).symm e


end NR15.Mouth
