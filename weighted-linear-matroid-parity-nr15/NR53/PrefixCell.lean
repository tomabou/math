import NR53.Pile

/-! Cumulative scalar entries are updated by the push itself. Pop and resize need no extra array operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pile
open Finset
variable {F : Type} [Field F] {n q i j a : ℕ} {h k : Pile F}

/-- Local invariant on every occupied frame. Lengths are those of the *previous* top. -/
def Sums (i : ℕ) (h : Pile F) := ∀ q, q < h.2.1 →
  let u := prefixAt h q
  let v := h.2.2 q
  prefixAt h (q+1) = (u.1+v.1,u.2.1+(if i = v.2.1 then v.1 else 0),u.2.2+v.2.2.1)

theorem Sums.empty (e : h.2.1 = 0) : Sums i h := fun q l => by omega

theorem prefix_zero (h : Pile F) : prefixAt h 0 = (0,0,0) := by simp [prefixAt]

theorem prefix_succ (h : Pile F) (q : ℕ) :
    prefixAt h (q+1) = (h.2.2 q).2.2.2.2 := by simp [prefixAt]

theorem Same.prefix (r : Same h k) (m : q ≤ h.2.1) : prefixAt h q = prefixAt k q := by
  cases q with
  | zero => rw [prefix_zero,prefix_zero]
  | succ q => rw [prefix_succ,prefix_succ,r.cells q m]

theorem Sums.same (t : Sums i h) (r : Same h k) : Sums i k := by
  intro q m
  rw [← r.height] at m
  rw [← r.prefix m,← r.prefix (Nat.le_of_lt m),← r.cells _ m]
  exact t _ m

theorem Sums.pop (t : Sums i h) : Sums i (pop h) :=
  fun q m => t q (lt_of_lt_of_le m (Nat.sub_le _ _))

theorem Sums.resize (t : Sums i h) (a : ℕ) : Sums i (resize h a) :=
  fun q m => t q m

theorem Sums.add (t : Sums i h) (a j : ℕ) (b : F) (z : Data F) :
    Sums i (add h a j b z i) := by
  intro q u
  change q < h.2.1+1 at u
  have s := previous h a j b z i
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|l
  · have v : prefixAt (Pile.add h a j b z i) h.2.1 = prefixAt h h.2.1 := (s.prefix le_rfl).symm
    dsimp only
    rw [v,prefix_succ]
    simp [Pile.add,accumulate]
  exact t.same s _ (by rw [← s.height];exact l)

end NR53.Front.Pile
