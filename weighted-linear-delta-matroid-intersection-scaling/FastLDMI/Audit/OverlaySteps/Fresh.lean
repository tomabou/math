import FastLDMI.Audit.OverlaySteps.Refresh
import FastLDMI.Audit.OverlaySteps.Flags

/-! Every allocation is independent of its initial contents. This
includes the entire trace, not only its length. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Finset

theorem log_eq {A : Type} {x y : Log A}
    (v : x.value = y.value) (t : x.tape = y.tape) : x = y := by
  cases x; cases y
  cases v; cases t; rfl

variable {U A : Type} [DecidableEq U]

theorem writeEach_tape (p : U → Log A) (l : List U) (x y : U → A) :
    (writeEach p l x).tape = (writeEach p l y).tape := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    simp only [writeEach]
    rw [ih _ (Function.update y i (p i).value)]

theorem record_tape (p : U → Log Bool) (l : List U) (x y : U → Bool) :
    (record p x l).tape = (record p y l).tape := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [record,ih]

variable [Fintype U]

theorem fill_fresh (d : Axis U) (p : U → Log A) (x y : U → A) :
    fill d p x = fill d p y := by
  refine log_eq ((fill_exact d p x).1.trans (fill_exact d p y).1.symm) ?_
  simp only [fill,writeEach_tape p _ x y]

theorem record_fresh (d : Axis U) (p : U → Log Bool) (x y : U → Bool) :
    record p x d.indices = record p y d.indices := by
  refine log_eq ?_ (record_tape ..)
  have a : (record p x d.indices).value.slots = (record p y d.indices).value.slots := by
    funext i
    have h : i ∈ d.indices := by rw [←List.mem_toFinset,d.complete]; exact mem_univ _
    rw [record_slot,record_slot,if_pos h,if_pos h]
  have b : (record p x d.indices).value.count = (record p y d.indices).value.count :=
    (record_count p x _ d.nodup).trans (record_count p y _ d.nodup).symm
  generalize (record p x d.indices).value = u at *
  generalize (record p y d.indices).value = v at *
  cases u; cases v; cases a; cases b; rfl

theorem update_fresh (d : Axis U) (P : Overlay U A) (m : U → Bool)
    (g : U → U → Log A) (x y : Uninit U A) :
    update d P m g x = update d P m g y := by
  have e : prepare d P (P.clock+1) m g x = prepare d P (P.clock+1) m g y := by
    funext i
    simp only [prepare,fill_fresh d (g i) (x.rows i) (y.rows i),
      fill_fresh d (fun j => g j i) (x.cols i) (y.cols i)]
  simp only [update,e,fill_fresh d _ x.directory y.directory]

/-- At an unmarked vertex the new directory links to the two original
lines. Rebuilding it requires no traversal of either line. -/
theorem shared (d : Axis U) (P : Overlay U A) {m : U → Bool}
    (g : U → U → Log A) (x : Uninit U A) (i : U) (unmarked : m i = false) :
    let Q := (update d P m g x).value
    Q.stamp i = P.stamp i ∧ Q.row i = P.row i ∧ Q.col i = P.col i ∧
    (prepare d P (P.clock+1) m g x i).time = 12 := by
  simp only [update,(fill_exact d _ x.directory).1,directory,prepare,unmarked]
  exact ⟨rfl,rfl,rfl,rfl⟩

end FastLDMI.Audit.OverlaySteps
