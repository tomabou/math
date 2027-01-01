import FastLDMI.Window.Work.Clash

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

namespace Desk
variable {d : Desk V K} {g : V → Option (Option V)} {m : V → V}

def wake (d : Desk V K) (m : V → V) (i : V)
    (a b : Option (Option V)) : Result (Desk V K) :=
  let j := if b.isSome then m i else i
  ⟨{ d with
      owner := Function.update d.owner (m i) (some j)
      kind := Function.update d.kind j (if b.isSome then .full else .pin)
      memo := Function.update d.memo j (if b.isSome then b else a) },
    steps [.read,.read,.jump,.read,.read,.jump,.read,.write,.read,.read,.read,.read,.read,
      .write,.write,.read,.read,.read,.read,.jump,.write,.write,.read,.read,.read,.read,
      .jump,.read,.write,.write,.read,.read,.read,.read,.read,.read,.write,.write]⟩

omit [Fintype V] in
theorem wake_cost (d : Desk V K) (m : V → V) (i : V) (a b : Option (Option V)) :
    (d.wake m i a b).cost = 38 := rfl

omit [Fintype V] [Field K] [DecidableEq V] in
theorem has (i : V) : (record s i).isSome = s.seen i := by
  cases u : s.seen i <;> simp [record,u]

omit [Fintype V] in
theorem choose (i : V) (s : State V K) (D : Data V K) :
    (if (record s (D.hub i)).isSome then record s (D.hub i) else record s i) =
      record s (s.keyOf D i) := by rw [has,State.keyOf]; split <;> rfl

theorem Plays.awaken (u : d.Plays D s R p) (v : s.Valid M) (x : s.starts i) :
    (d.wake D.hub i (record s i) (record s (D.hub i))).value.Plays D (s.wake D i) R p := by
  have y : (s.wake D i).mode i ≠ .off := by
    rw [(v.new_state (i := i) rfl).2,State.kindOf]
    split <;> simp
  have z : s.seen (s.keyOf D i) = true := by
    have r := (v.wake x).awake y
    rw [(v.new_state (i := i) rfl).1] at r
    exact r
  have eq : (if s.seen (D.hub i) then record s (D.hub i) else record s i) =
      record s (s.keyOf D i) := by rw [← has (s := s) (D.hub i)]; exact choose ..
  simp only [Desk.wake,has,eq]
  refine ⟨?_,?_,u.stamp,u.side,u.coeff,⟨?_,?_⟩,u.last,u.tape.congr rfl⟩
  · intro j
    change leader (Function.update d.owner (D.hub i) (some (s.keyOf D i))) (D.hub j) =
      if D.hub j = D.hub i then s.keyOf D i else s.tag j
    by_cases b : D.hub j = D.hub i
    · rw [b]; simp [leader]
    simp only [leader,Function.update_of_ne b,if_neg b]
    exact u.owner j
  · funext j
    simp [u.kind,Function.update_apply,State.wake]
  · intro j m o
    have r : j ≠ s.keyOf D i := by
      rintro rfl
      exact y ((State.has_tag ((v.wake x).shape.fix i)).1.symm.trans
        (by rw [(v.new_state (i := i) rfl).1]; exact o))
    change Function.update d.memo (s.keyOf D i) (record s (s.keyOf D i)) j = _
    rw [Function.update_of_ne r]
    exact u.memo.sleep j m (v.wake_live x o)
  intro j h
  change Function.update d.memo (s.keyOf D i) (record s (s.keyOf D i)) ((s.wake D i).tag j) =
    some (s.first ((s.wake D i).tag j))
  by_cases b : D.hub j = D.hub i
  · rw [(v.new_state b).1,Function.update_self,record,if_pos z]
  rw [(v.other_state x b).1,Function.update_of_ne (v.outside_key x b)]
  exact u.memo.active j (by rwa [State.active,(v.other_state x b).2] at h)

end Desk

end
end FastLDMI.Gliding
