import NR53.DelayLoop
import NR53.PositiveInput

/-! The zero-dimension guard leaves the computation on positive inputs unchanged. -/
set_option autoImplicit false
namespace NR53
variable {F : Type} [Field F] [DecidableEq F]

theorem paced_positive {Q : Input F → ℕ} {T : Active F → ℝ} (ht : Budget T) {f : Active F → Mem Bool}
    (hp : Paced F Subtype.val f T (fun i => Q i.val)) :
    Paced F (fun x : Input F => x) (onActive f noneChosen) (totalTime T) Q := by
  have h := total_budget ht
  have u := Fixed.var (F := F) (X := Input F)
  let b := fun x : Input F => if 0 < x.rows then decide (0 < x.pairs) else false
  have e (x : Input F) : b x = true ↔ 0 < x.rows ∧ 0 < x.pairs := by
    simp [b]
  have test : Fixed F b := Fixed.by_test ((Fixed.num 0).lt u.fst.fst)
    ((Fixed.num 0).lt u.fst.snd) (.bit false)
  apply Paced.congr (b := fun x => if b x then onActive f noneChosen x else noneChosen)
  · apply Paced.choose h ((test.paid id h).paced Q)
    · let g := fun i : {x // b x = true} =>
        (⟨i.val,(e i.val).mp i.property⟩ : Active F)
      have z := hp.pull g
      apply (z.mono (U := fun i => totalTime T i.val) ?_).congr
      · intro i
        rw [onActive,dite_eq_left ((e i.val).mp i.property)]
      · intro i
        rw [totalTime,onActive,dite_eq_left ((e i.val).mp i.property)]
    · exact ((Fixed.bit false).empty.paid _ (fun i : {x // b x = false} => h i.val)).paced _
  · intro x
    simp only [e,onActive]
    split <;> simp_all

end NR53
