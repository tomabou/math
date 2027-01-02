import NR15.Flag.PulseWindow
/-! Local proofs can be built by appending one stage at a time.
Every resulting journey gives a single covering interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Pulse
open NR53 NR15.Run NR15.Flag.Ordered Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ}

variable {d : Mem (Event F)} {x y z : Beacon}

inductive Journey (d : Mem (Event F)) (o : ℕ) (x : Beacon) : ℕ → Beacon → ℕ → Prop where
  | nil : Journey d o x o x 0
  | cons {t : ℕ} {y z : Beacon} {a b : ℕ} :
      Journey d o x t y a → Advances (d t) y z b → Journey d o x (t+1) z (a+b)

namespace Journey
variable (q : Journey d o x t y a)
include q

theorem mono : o ≤ t := by
  induction q with
  | nil => exact le_rfl
  | cons _ _ ih => exact Nat.le_succ_of_le ih

theorem app (w : Journey d t y v z b) : Journey d o x v z (a+b) := by
  induction w with
  | nil => exact q
  | cons _ h ih => rw [← add_assoc];exact .cons ih h

theorem realize :
    ∃ (e : Mem ℕ) (w : Mem Beacon), w t = y ∧ Debt.use o (t-o) e = a ∧
      ∀ j, o ≤ j → j < t → Advances (d j) (w j) (w (j+1)) (e j) := by
  induction q with
  | nil => exact ⟨fun _ => 0,fun _ => x,rfl,by simp [Debt.use],by intros;omega⟩
  | @cons t y z a b q m ih =>
    obtain ⟨e,w,h,s,f⟩ := ih
    have g := q.mono
    let e₁ j := if j = t then b else e j
    let w₁ j := if j = t+1 then z else w j
    refine ⟨e₁,w₁,ite_eq_left rfl,?_,?_⟩
    · have k : Debt.use o (t-o) e₁ = Debt.use o (t-o) e := by
        apply sum_congr rfl
        intro i k
        have := mem_range.mp k
        exact ite_eq_right (by omega)
      rw [show t+1-o=t-o+1 by omega,Debt.concatenated,k,s,Nat.add_sub_of_le g]
      simp [Debt.use,e₁]
    intro j v l
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with k|rfl
    · simp only [e₁,w₁,ite_eq_right (by omega : j ≠ t+1),ite_eq_right k.ne,
        ite_eq_right (by omega : j+1 ≠ t+1)]
      exact f _ v k
    simpa [e₁,w₁,h] using m

theorem certificate :
    ∃ e, Debt.Good (rule d) o (t-o) e ∧ Debt.use o (t-o) e = a := by
  obtain ⟨e,w,_,s,f⟩ := q.realize
  refine ⟨e,part ⟨fun i => w (o+i),fun i h => ?_⟩,s⟩
  dsimp only
  rw [← add_assoc]
  exact f _ (by omega) (by omega)

end Journey

theorem two (v : Advances (d o) x y a) (w : Advances (d (o+1)) y z b) :
    Journey d o x (o+2) z (a+b) := by
  have t : Journey d o x (o+1) y (0+a) := .cons .nil v
  rw [Nat.zero_add] at t
  exact .cons t w

theorem one (v : Advances (d o) x y a) : Journey d o x (o+1) y a :=
  by simpa using (show Journey d o x (o+1) y (0+a) from .cons .nil v)

end NR15.Flag.Aux.Pulse

