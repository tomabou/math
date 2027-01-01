import FastLDMI.BranchCosts.Guards

/-! A 22-instruction path through a nonempty child-list node, including all three dictionary tests. -/

namespace FastLDMI.BranchCosts
open LDMI Arms Arms.Dag Audit.Sites

variable {V K : Type} [DecidableEq V]

/-- Representation of a stored optional column in one integer cell.
The matching target is the column number itself. -/
def column : Option ℕ → ℤ
  | none => -1
  | some a => a

theorem column_matches (x : Option ℕ) (a : ℕ) :
    decide (column x = a) = decide (x = some a) := by
  apply Bool.eq_iff_iff.mpr
  cases x <;> simp only [column,decide_eq_true_eq,reduceCtorEq,Option.some.injEq]
  omega

variable (M T : Mask V) (bit : V → Bool) (u : V → V)
  (o : TJ.Extended.Reply V K) (r : ℕ)

/-- Pivot, column number, mask handles and the two child tables are
bound at entry to the scan. Conjunction is composed by connecting
destinations. Negating a guard just swaps its two destinations. -/
def rowTest (i j : V) : Guard :=
  both (both (both (both (both (probe M i) (check [.read,.jump] (bit i)))
    (probe M j)) (invert (probe T j))) (check [.jump] (decide (i ≠ o.pivot))))
    (check [.read,.jump] (decide (column (o.label i) = r)))

theorem rowTest_fits (i j : V) :
    fits (rowTest M T bit o r i j)
      ((M.ask i).result && bit i && (M.ask j).result && !(T.ask j).result &&
        decide (i ≠ o.pivot) && decide (o.label i = some r)) 17 := by
  unfold rowTest
  rw [column_matches]
  exact both_fits (both_fits (both_fits (both_fits (both_fits (probe_fits _ _)
    (check_fits _ _)) (probe_fits _ _)) (invert_fits (probe_fits _ _)))
    (check_fits _ _)) (check_fits _ _)

/-- End test, head, tail and mate lookup cost five operations. On success
only the result slot is written. A miss continues at the next node. -/
def seek : List V → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | i::l =>
    let g := rowTest M T bit o r i (u i)
    pre [.read,.jump,.read,.read,.read]
      (g (fun _ => ⟨true,steps [.write]⟩) (fun _ => seek l))

theorem strike_pos (l : List V) : 1 ≤ (strike M T bit u o r l).time := by
  cases l <;> rw [strike] <;> simp only [steps,List.length_cons,List.length_nil] <;> omega

def refines {A : Type} (x y : Measured A) := x.result = y.result ∧ x.time ≤ y.time

theorem seek_refines (l : List V) :
    refines (seek M T bit u o r l) (strike M T bit u o r l) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    have p := rowTest_fits M T bit o r i (u i)
      (fun _ => ⟨true,steps [.write]⟩) (fun _ => seek M T bit u o r l)
    have k := strike_pos M T bit u o r l
    obtain ⟨x,y⟩ := ih
    rw [refines,seek,strike]
    simp only [pre,ask_four,steps,List.length_cons,List.length_nil] at p ⊢
    split at p <;> rename_i e
    · simp only [e,Bool.true_or]
      exact ⟨p.1,by have t := p.2; change _ ≤ 17 + 1 at t; omega⟩
    · have q := Bool.eq_false_iff.mpr e
      simp only [q,Bool.false_or]
      exact ⟨p.1.trans x,by have t := p.2; change _ ≤ 17 + (seek M T bit u o r l).time at t; omega⟩

end FastLDMI.BranchCosts
