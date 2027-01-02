import NR53.Magnitude

/-! Paying for the guard and returning the empty set at zero dimension. -/
set_option autoImplicit false
namespace NR53
open Finset

abbrev Active (F : Type) := {x : Input F // 0 < x.rows ∧ 0 < x.pairs}

variable {F : Type} [Field F] [DecidableEq F]

def onActive {Y : Type} (f : Active F → Y) (base : Y) (x : Input F) : Y :=
  if h : 0 < x.rows ∧ 0 < x.pairs then f ⟨x,h⟩ else base

def noneChosen : Mem Bool := fun _ => false

noncomputable def totalTime (T : Active F → ℝ) (x : Input F) := onActive T 1 x

omit [Field F] [DecidableEq F] in
theorem total_budget {T : Active F → ℝ} (h : Budget T) : Budget (totalTime T) := by
  intro x
  unfold totalTime onActive
  split
  · exact h _
  · exact le_rfl

theorem paid_positive {T : Active F → ℝ} (ht : Budget T) {f : Active F → Mem Bool}
    (hp : Paid F Subtype.val f T) :
    Paid F (fun x : Input F => x) (onActive f noneChosen) (totalTime T) := by
  have h := total_budget ht
  have u := Fixed.var (F := F) (X := Input F)
  let b := fun x : Input F => if 0 < x.rows then decide (0 < x.pairs) else false
  have e (x : Input F) : b x = true ↔ 0 < x.rows ∧ 0 < x.pairs := by
    simp [b]
  have test : Fixed F b := Fixed.by_test ((Fixed.num 0).lt u.fst.fst)
    ((Fixed.num 0).lt u.fst.snd) (.bit false)
  apply Paid.congr (b := fun x => if b x then onActive f noneChosen x else noneChosen)
  · apply Paid.choose h (test.paid id h)
    · let g := fun i : {x // b x = true} =>
        (⟨i.val,(e i.val).mp i.property⟩ : Active F)
      have z := hp.pull g
      apply (z.mono (U := fun i => totalTime T i.val) ?_).congr
      · intro i
        rw [onActive,dite_eq_left ((e i.val).mp i.property)]
      · intro i
        rw [totalTime,onActive,dite_eq_left ((e i.val).mp i.property)]
    · exact (Fixed.bit false).empty.paid _ (fun i => h i.val)
  · intro x
    simp only [e,onActive]
    split <;> simp_all

omit [DecidableEq F] in
theorem empty_correct (x : Input F) (h : ¬ (0 < x.rows ∧ 0 < x.pairs)) :
    x.correct noneChosen := by
  have no : x.decode noneChosen = ∅ := by ext; simp [Input.decode,noneChosen]
  unfold Input.correct
  rw [no]
  refine ⟨free_empty _,fun K k => ?_⟩
  have a : K.card ≤ x.pairs := by simpa using card_le_univ K
  have b := k.card_le
  have e : K = ∅ := card_eq_zero.mp (by omega)
  exact le_of_eq (by rw [e])

omit [DecidableEq F] in
theorem correct_positive {f : Active F → Mem Bool} (hc : ∀ i : Active F, i.val.correct (f i))
    (x : Input F) : x.correct (onActive f noneChosen x) := by
  unfold onActive
  split
  · exact hc ⟨x,‹_›⟩
  · exact empty_correct _ ‹_›

end NR53
