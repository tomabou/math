import Rank2.Online.Address

/-! Bisect a list by advancing two cursors at different speeds.
Each step examines at most three constructors. -/
set_option autoImplicit false
namespace Rank2.Online
variable {A : Type}

def bisect (xs ys : List A) : Run (List A × List A) :=
  match ys, xs with
  | _::_::ys', x::xs' =>
    let t := bisect xs' ys'
    ⟨(x::t.val.1,t.val.2),16+t.work,t.peak⟩
  | _, _ => .step ([],xs) 8
termination_by structural ys

theorem bisect_ok (xs ys : List A) (h : ys.length ≤ xs.length) :
    let t := bisect xs ys
    t.val.1++t.val.2 = xs ∧ t.val.1.length = ys.length/2 ∧
      t.work ≤ 8*ys.length+8 ∧ t.peak=0 := by
  induction ys using List.twoStepInduction generalizing xs with
  | nil => simp [bisect,Run.step]
  | singleton y => simp [bisect,Run.step]
  | cons_cons x y ys ih =>
    cases xs with
    | nil => simp at h
    | cons z xs =>
      simp only [List.length_cons] at h
      obtain ⟨e,h₁,h₂,h₃⟩ := ih xs (by omega)
      simp only [bisect,List.cons_append,e,List.length_cons,h₃]
      exact ⟨trivial,by omega,by omega,trivial⟩

theorem halves (xs : List A) (h : 2 ≤ xs.length) :
    let t := bisect xs xs
    t.val.1++t.val.2 = xs ∧ t.val.1.length = xs.length/2 ∧
      t.val.2.length = xs.length-xs.length/2 ∧
      0 < t.val.1.length ∧ 0 < t.val.2.length ∧
      t.work ≤ 8*xs.length+8 ∧ t.peak=0 := by
  obtain ⟨e,h₁,h₂,h₃⟩ := bisect_ok xs xs le_rfl
  have ht := congrArg List.length e
  rw [List.length_append] at ht
  exact ⟨e,h₁,by omega,by omega,by omega,h₂,h₃⟩

end Rank2.Online
