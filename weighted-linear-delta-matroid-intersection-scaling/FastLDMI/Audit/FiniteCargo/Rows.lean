import FastLDMI.Global.Manual.Catalog
import FastLDMI.Global.Slate.Index

/-! A common exclusive column bound for all rows. Entries below the bound can be represented by finite arrays, and the conventional default is used everywhere else. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}

variable {A : Type}

def Rows (L : ℕ) (r : Slate.Index V (Option A)) : Prop :=
  ∀ i k, L ≤ k → r i k = none

def limitRow (r : Slate.Index V (Option A)) (L : ℕ) (i : V) (j : Fin L) :=
  r i j.val

def total (r : V → Fin L → Option A) (i : V) (k : ℕ) :=
  if h : k < L then r i ⟨k,h⟩ else none

theorem Rows.finite {r : Slate.Index V (Option A)} (h : Rows L r) :
    total (limitRow r L) = r := by
  funext i k
  unfold total
  split
  · rfl
  exact (h i k (by omega)).symm

theorem Rows.mono {r : Slate.Index V (Option A)} (h : Rows L r) {M : ℕ} (u : L ≤ M) :
    Rows M r :=
  fun i k e => h i k (u.trans e)

theorem Rows.change [DecidableEq V] {r : Slate.Index V (Option A)} (h : Rows L r)
    (j : V) {n : ℕ} (u : n < L) (w : Option A) :
    Rows L (Slate.change r j n w) := by
  intro i k t
  unfold Slate.change
  by_cases e : i = j
  · subst i
    rw [Function.update_self,Function.update_of_ne (show k ≠ n by omega)]
    exact h j k t
  rw [Function.update_of_ne e]
  exact h i k t

theorem rows_empty [Fintype V] [DecidableEq V] (v : Axis V) :
    Rows L (Slate.empty v (none : Option A)).val := by
  rw [Slate.empty_val]
  exact fun _ _ _ => rfl

end
end FastLDMI.FiniteCargo
