import NR15.Flag.DebtSplit

/-! Relabelling a retained segment. No common IDs are required
for the representatives of different ordinary copies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}


def Map (X Y : Rule) (o p n : ℕ) :=
  ∀ s l, s+l ≤ n → ∀ q r : ℕ → ℕ, (∀ i < l, q (o+s+i) = r (p+s+i)) →
    X (o+s) l q → Y (p+s) l r

variable (f : Map X Y o p n)
include f

theorem Map.limit (u : m ≤ n) : Map X Y o p m :=
  fun s l h => f s l (h.trans u)

theorem Map.suffix (u : k+l ≤ n) : Map X Y (o+k) (p+k) l := by
  intro s w h a b e t
  rw [add_assoc] at t ⊢
  exact f (k+s) w (by omega) a b (by simpa only [add_assoc] using e) t

def move (q : ℕ → ℕ) (o p i : ℕ) := q (o+(i-p))

omit f in
theorem moved (q : ℕ → ℕ) (o p n : ℕ) : use p n (move q o p) = use o n q := by
  unfold use
  apply sum_congr rfl
  intro i _
  simp [move]

theorem Map.good (h : Good X o n q) : Good Y p n (move q o p) := by
  intro i j l r
  have e : p + (i-p) = i := by omega
  rw [← e]
  apply f (i-p) j (by omega) q _ _ (h _ _ (by omega) (by omega))
  intro a _
  unfold move
  congr 1
  omega

theorem Bound.map (h : Bound X A B o n k) : Bound Y A B p n k := by
  induction h generalizing p with
  | nil o => exact .nil _
  | single o => exact .single _
  | @run o n q h =>
    rw [← moved q o p n]
    exact .run (f.good h)
  | @app o l m i j _ _ ih₁ ih₂ =>
    exact .app (ih₁ (f.limit (Nat.le_add_right ..))) (ih₂ (f.suffix le_rfl))

theorem Map.le (A B : ℕ) : value Y A B p n ≤ value X A B o n :=
  ((optimal ..).map f).ge

end NR15.Flag.Debt

