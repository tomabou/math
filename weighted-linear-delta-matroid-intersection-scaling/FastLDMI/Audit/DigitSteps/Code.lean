import FastLDMI.Audit.DigitSteps.Table

/-! # Executing the local code grammar from computed intermediate values -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


/-- All data passed to later instructions come from earlier computations.
The function indexing a code block is used only by the specification. -/
def eval {A B : Type} {f : A → B} (p : Code f) : A → Local B :=
  match p with
  | .atom a => perform a
  | .pair a b => fun x =>
      let u := eval a x
      let v := eval b x
      ⟨(u.value,v.value),u.log ++ v.log ++ [.writeLeft,.writeRight]⟩
  | .seq a b => fun x =>
      let u := eval a x
      let v := eval b u.value
      ⟨v.value,u.log ++ [.pass] ++ v.log⟩
  | .bind a b => fun x =>
      let u := eval a x
      let v := eval b (x,u.value)
      ⟨v.value,u.log ++ [.writeLeft,.writeRight,.pass] ++ v.log⟩
  | .cond c a b => fun x =>
      let u := eval c x
      let v := if u.value then eval a x else eval b x
      ⟨v.value,u.log ++ [.branch u.value] ++ v.log⟩
  | .table _ a => fun x => tabulate (fun i => eval a (x,i))
  | .all _ a => fun x => scan (fun i => eval a (x,i))

variable {f : A → B}

private theorem congrTwo {D E F : Type} (f : D → E → F) {x y : D} {z w : E}
    (a : x = y) (b : z = w) : f x z = f y w := by rw [a,b]

theorem eval_spec (p : Code f) (x : A) :
    (eval p x).value = f x ∧ (eval p x).cost = p.time x := by
  induction p with
  | atom a => exact perform_spec a x
  | pair a b ha hb =>
    obtain ⟨u,r⟩ := ha x
    obtain ⟨v,s⟩ := hb x
    simp only [eval,Code.time,Local.cost,List.length_append,List.length_cons,List.length_nil]
    exact ⟨congrTwo Prod.mk u v,by unfold Local.cost at r s; omega⟩
  | seq a b ha hb =>
    obtain ⟨u,r⟩ := ha x
    simp only [eval,Code.time,Local.cost,List.length_append,List.length_cons,List.length_nil,u]
    exact ⟨(hb _).1,by rw [← r,← (hb _).2]; unfold Local.cost; omega⟩
  | bind a b ha hb =>
    obtain ⟨u,r⟩ := ha x
    simp only [eval,Code.time,Local.cost,List.length_append,List.length_cons,List.length_nil,u]
    exact ⟨(hb _).1,by rw [← r,← (hb _).2]; unfold Local.cost; omega⟩
  | cond c a b hc ha hb =>
    obtain ⟨u,r⟩ := hc x
    simp only [eval,Code.time,Local.cost,List.length_append,List.length_cons,List.length_nil,u]
    split
    · exact ⟨(ha x).1,congrTwo (· + ·) (congrArg (· + 1) r) (ha x).2⟩
    · exact ⟨(hb x).1,congrTwo (· + ·) (congrArg (· + 1) r) (hb x).2⟩
  | table m a h =>
    rw [eval,Code.time,tabulate_time]
    exact ⟨funext fun i => (tabulate_val _ i).trans (h (x,i)).1,
      congrArg (Code.visits m) (funext fun i => (h (x,i)).2)⟩
  | all m a h =>
    rw [eval,Code.time,scan_time,scan_val]
    exact ⟨congrArg scanAnd (funext fun i => (h (x,i)).1),
      congrArg (Code.visits m) (funext fun i => (h (x,i)).2)⟩

theorem code_iff (p : Code f) (x : A) (y : B) (n : Nat) :
    p.run x y n ↔ (eval p x).value = y ∧ (eval p x).cost = n := by
  rw [(eval_spec p x).1,(eval_spec p x).2]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

end FastLDMI.Scaling.DigitSteps
