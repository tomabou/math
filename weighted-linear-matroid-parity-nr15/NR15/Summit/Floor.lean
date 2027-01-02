import NR15.Summit.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : Machine F S X} {d : Plan}

theorem positive (d : Plan) (t : Stage F) (n : ℕ) : 0 ≤ d.call t n :=
  mul_nonneg (zero_le_one.trans (d.one t)) (Cost.rootRate_nonneg ..)

theorem charges (d : Plan) (t : Stage F) (l : List ℕ) :
    0 ≤ (l.map (d.call t)).sum := by
  induction l with
  | nil => simp
  | cons i l h =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (positive ..) h

theorem min_price (d : Plan) (b : Counts) (w : a.Chain t s g x l ds σ) :
    d.call t g ≤ d.price t b l := by
  unfold Plan.price
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (d.flip_ge t) (by positivity)))
  cases w with
  | last => simp
  | @more _ _ _ l _ _ _ _ _ _ _ _ =>
    rw [List.map_cons,List.sum_cons]
    exact le_add_of_nonneg_right (charges d t l)

theorem first_charge (d : Plan) (t : Stage F) (h : 0 < g) :
    d.call t 1 ≤ d.call t g := by
  unfold Plan.call Cost.rootRate
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (d.one t))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast h)) (by positivity)

theorem each_row (d : Plan) (t : Stage F) : 1 ≤ (t.rows:ℝ) ∧
    (t.rows:ℝ) ≤ d.call t 1 := ⟨by exact_mod_cast t.bounds.2.1, d.enough t Nat.one_pos⟩


end NR15.Summit
