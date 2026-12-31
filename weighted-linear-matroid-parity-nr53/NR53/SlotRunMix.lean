import NR53.SlotRunAxes

/-! The only bucket testing two different old pivots is the bucket of the new pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def clash (x : Refill.File F) (o : ℕ) :=
  ∃ i < x.width, touches x o i = true ∧ headAt x o i ≠ headAt x o (peak x o)

theorem center_hit (g : Nested x) (h : o < x.count) :
    center x o i = peak x o ↔ touches x o i = true := by
  unfold center
  split
  next e => exact iff_of_true rfl e
  next e =>
    refine iff_of_false ?_ e
    intro t
    exact e (t.symm ▸ (g.has _ h).2)

theorem mixed_iff (p : ℕ) (tip : Mem ℕ) (E : j < x.width) :
    (event x p tip o).bind.1.mixed j = true ↔
    ∃ i < x.width, point x o i ≠ point x o j ∧ center x o i = j := by
  let y := (event x p tip o).bind.1
  change (!(decide (bucket y.now (fun i => !(decide (y.old i = y.old (y.now i))))
    x.width j = 0))) = true ↔ _
  rw [Bool.not_eq_true',decide_eq_false_iff_not]
  refine bucket_iff.trans ?_
  constructor
  · rintro ⟨i,e,r,t⟩
    rw [Bool.not_eq_true',decide_eq_false_iff_not] at r
    have w : center x o i = j := (now_eq p tip _ e).symm.trans t
    have m : y.old i ≠ y.old j := by rw [← t];exact r
    exact ⟨i,e,fun h => m (((old_eq p tip _ e).trans h).trans (old_eq p tip _ E).symm),w⟩
  · rintro ⟨i,e,r,t⟩
    have w : y.now i = j := (now_eq p tip _ e).trans t
    refine ⟨i,e,?_,w⟩
    rw [Bool.not_eq_true',decide_eq_false_iff_not,w]
    exact fun h => r (((old_eq p tip _ e).symm.trans h).trans (old_eq p tip _ E))

theorem check_clash (p : ℕ) (tip : Mem ℕ) (g : Nested x) (h : o < x.count)
    (e : j < x.width) :
    (event x p tip o).bind.1.mixed j = true ↔ j = peak x o ∧ clash x o := by
  rw [mixed_iff p tip e]
  constructor
  · rintro ⟨i,b,t,r⟩
    by_cases q : touches x o i = true
    · have z := r.symm.trans ((center_hit g h).2 q)
      rw [z,point,ite_eq_left q,point,ite_eq_left (g.has o h).2] at t
      exact ⟨z,i,b,q,t⟩
    rw [center,ite_eq_right q] at r
    exact False.elim (t (congrArg (point x o) r))
  rintro ⟨rfl,i,b,q,t⟩
  exact ⟨i,b,by rw [point,ite_eq_left q,point,ite_eq_left (g.has o h).2];exact t,(center_hit g h).2 q⟩

end NR53.Branched.Restitch.Slim
