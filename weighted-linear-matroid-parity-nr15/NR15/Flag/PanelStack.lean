import NR15.Flag.PanelMove

/-! Sum all forward and inverse shifts at one fixed level of
the time subdivision. A stack cell labels one intersection of a
creation and retirement segment. The implementation only receives
its current rectangular input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}

variable {M r : ℕ} {S : Finset Cell} {A B : ℕ → ℕ} {u : Cell → ℕ}
    {x : ℕ → Input F}


def listing (m : ℕ) (x : ℕ → Input F) : Assembly.Jobs F :=
  (m,fun i => problem (ordered (x i) 1))

structure Stack (m : ℕ) (x : ℕ → Input F) (n M r : ℕ) (S : Finset Cell)
    (A B : ℕ → ℕ) (u : Cell → ℕ) where
  index : S.image Prod.fst = range m
  nested : NoCorner S
  weight : ∀ d ∈ S, A d.1 ≤ B d.2
  positive : 0 < r
  thin : r ≤ M*M
  height : 0 < M
  table : ∀ i < m, rows (x i).1 * cols (x i).1 ≤ n*A i
  prepare : ∀ i < m, rows (x i).1 * (len (x i).1 + 1) ≤ n*A i
  limit : ∀ i < m, min (cols (x i).1) (rows (x i).1) ≤ r
  fixed : ∀ i < m, cap (x i).1 = M
  shape : ∀ i < m, Shape (x i) n
  cover : ∀ i < m, Cover (x i) (portions S i)
  charged : ∀ i, ∀ h : i < m, ∀ d ∈ portions S i, (cover i h).marks d ≤ u d

namespace Stack
variable (s : Stack m x n M r S A B u)
include s

theorem allowed (h : i < m) :
    Valid (x i) n (portions S i).card (Assembly.visits S u i) :=
  (s.cover i h).permit (s.shape _ h) le_rfl (sum_le_sum (s.charged _ h))

def manifest : Assembly.Schedule (listing m x) n M r S A B u where
  index := s.index
  stack := s.nested
  weight := s.weight
  positive := s.positive
  table := s.table
  prepare := s.prepare
  limit := s.limit
  fixed := s.fixed
  xPos i h := (s.shape i h).xPos
  yPos i h := (s.shape i h).yPos
  xLe i h := (s.shape i h).xLe
  yLe i h := (s.shape i h).yLe
  pos := s.height
  unit _ _ := one_pos
  thin := s.thin
  sources _ h := ((s.allowed h).ord 1 one_pos).plan.sources
  legal i _ := legal_rows (ordered (x i) 1)
  ranges _ h := ((s.allowed h).ord 1 one_pos).plan.ranges
  record i h := ((s.cover i h).linear (L:=1) one_pos).record
  use := s.charged

theorem bound (h : 0 ≤ δ) (L : ℕ) :
    (∑ i ∈ range m, amount δ (x i) n (portions S i).card (Assembly.visits S u i) L) ≤
      (L+1:ℝ)*Assembly.total δ n M r S A B u := by
  unfold amount
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (s.manifest.sum h) (by positivity)

end Stack
end NR15.Flag.Replay
