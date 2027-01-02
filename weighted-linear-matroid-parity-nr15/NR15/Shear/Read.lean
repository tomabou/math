import NR15.Shear.Span

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem telescoping (a : Correct x A t) (h : j < cols x) (i : ℕ) (r : b ≤ t) :
    step x t i j = step x b i j +
      ∑ u ∈ range t, if live x i b u then coef x i u * A u j else 0 := by
  induction t, r using Nat.le_induction with
  | base =>
    rw [sum_eq_zero,add_zero]
    intro u m
    have e : ¬ live x i b u := fun z => (mem_range.mp m).not_ge (mem_live.mp z).1
    exact ite_eq_right e
  | succ t r ih =>
    have d : Correct x A t := fun u g => a u (Nat.lt_succ_of_lt g)
    rw [sum_range_succ, ← add_assoc, ← ih d, at_succ,a t (Nat.lt_succ_self _) _ h]
    by_cases z : coef x i t = 0
    · simp [live,z]
    · rw [ite_eq_left (mem_live.mpr ⟨r,z⟩)]

abbrev Lookup := (ℕ × ℕ) × Ids

def query (x : Chart F) (i t : ℕ) : Lookup :=
  ((i,prev x i t),events x i (prev x i t) t)
def value (x : Chart F) (A : Grid F) (l : Lookup) (j : ℕ) :=
  (if l.1.2 = 0 then old x l.1.1 j else A (l.1.2-1) j) +
    ∑ u : Fin l.2.1, coef x l.1.1 (l.2.2 u.val) * A (l.2.2 u.val) j

theorem value_eq (d : Regular x) (a : Correct x A t) (h : j < cols x)
    (e : t ≤ len x) (i : ℕ) : value x A (query x i t) j = step x t i j := by
  have r := (prev_spec x i t).1
  rw [telescoping a h i r,base_eq d a e h]
  dsimp only [value,query,events]
  let f := fun u => coef x i u * A u j
  let z := enumerate_spec (live x i (prev x i t)) t
  rw [Windows.list_sum z f,Windows.group,sum_filter]


end NR15.Shear
