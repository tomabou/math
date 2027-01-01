import FastLDMI.Gate.View.Flow

/-! # Tail-first execution of the child list

The list dispatcher pays for exactly the same reads, the head reference
and the two bindings as `Pulse.roll`. Only the state returned by the
executed tail is available to the next step.
-/
namespace FastLDMI.Gate.View.Flow
noncomputable section

variable {A B : Type}

inductive Roll (k : A → B → Flow B) (y : B) : List A → B → ℕ → Prop
  | nil : Roll k y [] y 3
  | cons {i l x t v u} : Roll k y l x t → (k i x).run v u →
      Roll k y (i::l) v (4+1+1+t+1+u)

theorem Roll.check {k : A → B → Flow B} {y : B} {l : List A} {v t}
    (q : Roll k y l v t) :
    let r := Pulse.roll l Pulse.ref y (fun i x => (k i x).old)
    r.val = v ∧ r.time = t := by
  induction q with
  | nil => exact ⟨rfl,rfl⟩
  | @cons i l x t v u tail step ih =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨c,d⟩ := (k i x).agrees step
    simp only [Pulse.roll,Pulse.ref_val,Pulse.ref_time,a,b,c,d,and_self]

def roll (l : List A) (y : B) (k : A → B → Flow B) : Flow B where
  old := Pulse.roll l Pulse.ref y (fun i x => (k i x).old)
  run := Roll k y l
  agrees r := r.check

theorem roll_live (l : List A) (y : B) (k : A → B → Flow B)
    (h : ∀ i ∈ l, ∀ x, (k i x).Live) : (roll l y k).Live := by
  induction l with
  | nil => exact ⟨_,_,Roll.nil⟩
  | cons i l ih =>
    obtain ⟨x,t,tail⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    obtain ⟨v,u,step⟩ := h i List.mem_cons_self x
    exact ⟨_,_,Roll.cons tail step⟩

end
end FastLDMI.Gate.View.Flow
