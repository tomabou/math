import FastLDMI.Tier.Focus.Issue

/-! # Orders of execution of a masked chronological tape -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Pulse
noncomputable section
variable {I A B : Type} {m n k : ℕ} {i j : Fin k}
    {f g t : Fin k → A → A} {s : Fin k → B → B} {p q : Fin k → Prop}


def down (f : Fin k → A → A) : (m : ℕ) → m ≤ k → A → A
  | 0,_ => id
  | j+1,h => down f j (Nat.le_of_succ_le h) ∘ f ⟨j,h⟩

def up (f : Fin k → A → A) : (m : ℕ) → m ≤ k → A → A
  | 0,_ => id
  | j+1,h => f ⟨j,h⟩ ∘ up f j (Nat.le_of_succ_le h)

@[simp] theorem down_zero (f : Fin k → A → A) (x : A) : down f 0 (Nat.zero_le k) x = x := rfl

@[simp] theorem up_zero (f : Fin k → A → A) (x : A) : up f 0 (Nat.zero_le k) x = x := rfl

theorem down_step (f : Fin k → A → A) (i : Fin k) (x : A) :
    down f (i.val+1) i.isLt x = down f i.val i.isLt.le (f i x) := rfl

theorem up_step (f : Fin k → A → A) (i : Fin k) (x : A) :
    up f (i.val+1) i.isLt x = f i (up f i.val i.isLt.le x) := rfl

theorem down_commute (f : Fin k → A → A) (g : A → A) {m : ℕ} (d : m ≤ k)
    (h : ∀ i : Fin k, i.val < m → Function.Commute (f i) g) :
    Function.Commute (down f m d) g := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [down,Function.comp_apply,Function.comp_apply,h ⟨_,d⟩ (Nat.lt_succ_self _)]
    exact ih (Nat.le_of_succ_le d) (fun i u => h i (by omega)) _

theorem up_commute (f : Fin k → A → A) (g : A → A) {m : ℕ} (d : m ≤ k)
    (h : ∀ i : Fin k, i.val < m → Function.Commute (f i) g) :
    Function.Commute (up f m d) g := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [up,Function.comp_apply,Function.comp_apply]
    rw [ih (Nat.le_of_succ_le d) (fun i u => h i (by omega))]
    exact h ⟨_,d⟩ (Nat.lt_succ_self _) _

def keep (p : Fin k → Prop) [DecidablePred p] (f : Fin k → A → A) :=
  fun i => if p i then f i else id

theorem keep_true [DecidablePred p] (h : p i) (f : Fin k → A → A) :
    keep p f i = f i := if_pos h

theorem keep_false [DecidablePred p] (h : ¬p i) (f : Fin k → A → A) :
    keep p f i = id := if_neg h

end
end FastLDMI.Tier.Pass
