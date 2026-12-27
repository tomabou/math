import GeneralMatching.Update.Tests

/-! 補題 4。分数を 2L 倍した自然数で全ての上限・下限を述べる。 -/
namespace GM.Move
open Twin Finset
noncomputable section

structure Bounds (F : Tree) (G : Network) (c y : ℕ → Money) (L : ℕ) (w : ℕ → ℕ)
    (b r : ℕ → Money) (x : ℕ → ℕ) : Prop extends Shift F G c y b r where
  lower : ∀ i ∈ F.R, 2*L ≤ volume F G x i + 2*w i
  raise : ∀ i ∈ F.R, 0 < b i → volume F G x i + 2*w i = 2*L
  drop : ∀ i ∈ F.I, 0 < r i → 2*L ≤ volume F G x i
  spare : ∀ i ∈ F.I, (i ∈ F.leaves ∨ r i < y i) → volume F G x i ≤ 2*L
  active : ∀ e ∈ outsideSet F G, 0 < x e → Tight F G.toEnds c (updated F y b r) e

variable {F : Tree} {G : Network} {c y z b r : ℕ → Money} {l : Clauses}
  {q L : ℕ} {w x : ℕ → ℕ} {d : Twin.Objective} {m : Clause → ℕ} {i j : ℕ}

theorem multipliers (h : Target F L w d) (row : Rows F G c y l) (eq : F.leaves = G.V)
    (sol : Solves d l m z) :
    Bounds F G c y L w (inc z) (dec F z) (coeff G (slack F G.toEnds c y) m) := by
  have test := tests h row sol
  refine ⟨(row.ok eq).mp sol.valid,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [test.root eq hi]; omega
  · intro i hi pos
    have zero : m (nonneg i) = 0 := by
      by_contra n
      have e := sol.tight _ (row.root hi) n
      rw [eval_nonneg,bound_nonneg] at e
      exact (add_neg (neg_neg_of_pos pos) (neg_neg_of_pos pos)).ne e
    rw [test.root eq hi,zero]; omega
  · intro i hi pos
    have zero : m (floorRow F i) = 0 := by
      by_contra n
      have e := sol.tight _ (row.floor hi) n
      rw [eval_floor,bound_floor,neg_eq_zero] at e
      exact pos.ne' e
    have t := test.node eq hi
    rw [zero] at t; omega
  · intro i hi cond
    have t := test.node eq hi
    by_cases hb : i ∈ F.branch
    · have hz := cond.resolve_left (Tree.mem_branch.mp hb).2
      have zero' : m (capRow F y i) = 0 := by
        by_contra n
        have e := sol.tight _ (row.cap hb) n
        rw [eval_cap,bound_cap] at e
        exact hz.ne e
      rw [if_pos hb,zero'] at t; omega
    · rw [if_neg hb] at t; omega
  · intro e he nz
    obtain ⟨ha,hb⟩ := bounds_I eq (outside_sub F G he)
    have ht := sol.tight _ (row.edge he) (Nat.ne_of_gt nz)
    rw [eval_edge,bound_edge] at ht
    rw [Tight,updated_sum,outside_delta ha hb (mem_outside.mp he).2,
      delta_eq z ha,delta_eq z hb,ht,slack,add_sub_cancel]

theorem Bounds.exclusive (h : Bounds F G c y L w b r x)
    (positive : ∀ i ∈ F.R, 0 < w i) (hi : i ∈ F.R) (hb : 0 < b i)
    (hj : j ∈ F.D i) : r j = 0 := by
  have hj' := F.sub _ (F.roots hi) hj
  symm
  apply (h.dec _ hj').eq_or_lt.resolve_right
  intro hz
  have le : volume F G x j ≤ volume F G x i :=
    load_mono (Tree.descend (F.roots hi) hj)
  have := h.raise _ hi hb
  have := h.drop _ hj' hz
  have := positive _ hi
  omega

end
end GM.Move
