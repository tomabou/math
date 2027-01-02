import NR15.Last.Valid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open NR53.Elim RangeCheck

theorem act (hw : w ≤ t) {i : ℕ} (hi : i < n) (ha : loc n w t X i < w)
    (h : ∀ j < t, X i j = 0) : False := by
  have ht := hw.trans (Nat.le_add_right _ n)
  have v := solve_blank (X:=rectangle n t X) ht
    (hi.trans_le (Nat.le_pow_clog (by decide : 1 < 2) n)) (by
      intro k _
      by_cases u : k < t
      · rw [rectangle_in _ hi u,h k u]
      · simp [rectangle,tab,hi,u])
  have e := (eliminate_spec hw n X).2.pivot _ hi ha _ hi
  rw [ite_eq_left rfl] at e
  exact zero_ne_one ((v _ (ha.trans_le ht)).symm.trans e)

/-- A row strip, carrying at most u independent rows of earlier strips.
The extra zero row avoids a dimension test even if the strip is empty. -/
def board (A : Grid F) (s z : Stack) : Grid F :=
  rectangle s.1 z.1 (fun i j => A (s.2 i) (z.2 j))

def label (A : Grid F) (s z : Stack) :=
  loc (s.1+1) z.1 (z.1+(s.1+1)) (board A s z)
def positions (A : Grid F) (s z : Stack) :=
  awake (s.1+1) z.1 (label A s z)
def amount (A : Grid F) (s z : Stack) (u : ℕ) :=
  min (positions A s z).1 u
def strip (A : Grid F) (s z : Stack) (u : ℕ) : Answer :=
  let n := amount A s z u
  ((n,tab 0 n (fun i => s.2 ((positions A s z).2 i))),
      tab 0 n (fun i => z.2 (label A s z ((positions A s z).2 i))))

theorem on_board {i : ℕ} (h : i < (positions A s z).1) :
    (positions A s z).2 i < s.1 ∧ label A s z ((positions A s z).2 i) < z.1 := by
  obtain ⟨q,b⟩ := picked h
  refine ⟨?_,b⟩
  by_contra! u
  apply act (Nat.le_add_right _ _) q b
  intro j _
  have e : ¬ (awake (s.1+1) z.1 (label A s z)).2 i < s.1 := not_lt.mpr u
  simp [board,rectangle,tab,e]

theorem strip_hit {i : ℕ} (h : i < (strip A s z u).1.1) :
    (strip A s z u).1.2 i = s.2 ((positions A s z).2 i) ∧
    (strip A s z u).2 i = z.2 (label A s z ((positions A s z).2 i)) :=
  by change i < amount A s z u at h; simp [strip,tab_in _ _ h]

theorem strip_le : (strip A s z u).1.1 ≤ (positions A s z).1 := min_le_left _ _

theorem strip_minor (h : k ≤ (strip A s z u).1.1) :
    Regular (pivot A k (strip A s z u).1.2 (strip A s z u).2) := by
  have a := h.trans strip_le
  have p := all_prefix (Nat.le_add_right _ _) a
  apply Eq.mpr _ p
  apply congrArg Regular
  ext i j
  change A _ _ = board A s z ((positions A s z).2 i.val)
    (label A s z ((positions A s z).2 j.val))
  rw [(strip_hit (i.isLt.trans_le h)).1,(strip_hit (j.isLt.trans_le h)).2,
    board,rectangle_in _ (on_board (i.isLt.trans_le a)).1 (on_board (j.isLt.trans_le a)).2]


end NR15.Last
