import NR15.Flag.SluiceStage
/-! Recover all final readings and the pivot reading of every
stage at its own time. Neither direction changes the latter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}

abbrev Answer (F : Type) := Grid F × Grid F
def result (x : Job F) := Debt.trace (chart x)
def pin (z : (Job F × Mem ℕ) × Answer F) (t j : ℕ) :=
  if z.1.2 (((path z.1.1).2 t).2.1) = 0 then 0 else z.2.2 (pass z.1.1 t) j

def ending (x : Job F) := if back x then 0 else depth x

variable (s : Law x n) {W : ℕ → Grid F} (a₀ : Walk x W) (a₁ : Each x W)
include s a₀ a₁

theorem run (h : t ≤ depth x) (p : i < (rows x).1) (q : j < (cols x).1) :
    Shear.step (chart x) t i j = W (time x t) ((cols x).2 j) ((rows x).2 i) := by
  induction t generalizing i with
  | zero =>
    change rectangle (rows x).1 (cols x).1 (start x) i j = _
    rw [rectangle_in _ p q]
    exact a₀ _ (named q) _ (named p)
  | succ t ih =>
    have u : t < depth x := h
    change Shear.step (chart x) t i j +
      Shear.coef (chart x) i t * Shear.step (chart x) t (Shear.tip (chart x) t) j = _
    rw [ih u.le p,ih u.le (s.valid u).1]
    exact advance s a₁ u (named q) p

theorem terminal (p : i < (rows x).1) (q : j < (cols x).1) :
    (result x).1 i j = W (ending x) ((cols x).2 j) ((rows x).2 i) := by
  have l : time x (depth x) = ending x := by simp [time,move,ending]
  have e := run s a₀ a₁ le_rfl p q
  rw [l] at e
  exact (s.ray.left p q).trans e

theorem pinned (h : t < depth x) (q : j < (cols x).1) :
    pin ((x,num (rows x)),result x) t j =
    read (rows x) (W t ((cols x).2 j)) (((path x).2 t).2.1) := by
  let a := (((path x).2 t).2.1)
  change (if num (rows x) a = 0 then 0 else (result x).2 (pass x t) j) = _
  have l : pass x (pass x t) = t := visit_visit h
  have b : pivot x (pass x t) = a := by rw [pivot,here,l]
  by_cases w : a ∈ Tile.names (rows x)
  · obtain ⟨i,p,e⟩ := mem_image.mp w
    have y := mem_range.mp p
    have f := s.pin (pass_lt h) y (b.trans e.symm)
    have g : num (rows x) a ≠ 0 := by rw [← e,numbered s.indexes y];omega
    rw [ite_eq_right g]
    have r := unchanged s a₁ (pass_lt h) (named q)
    rw [b,l] at r
    have p₀ : a ∈ Tile.names (rows x) := mem_image.mpr ⟨_,p,e⟩
    change _ = read _ _ a
    rw [← r,read,ite_eq_left p₀,← e]
    refine (s.ray.right (pass_lt h) q).trans ?_
    rw [f]
    exact run s a₀ a₁ (pass_lt h).le y q
  rw [ite_eq_left (absent w)]
  exact (ite_eq_right w).symm

end NR15.Flag.Aux.Sluice

