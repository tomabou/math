import FastLDMI.Window.Work.Region

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-! # Indexing the agenda

The same per-hub lists can be reused on every restricted scan. They are
charged to the decrease of the number of sleeping axes when a star wakes.
An entry outside the current permission mask is discarded immediately.
-/

structure Agenda (V : Type) where
  index : Index V
  family : V → List V
  mask : V → Bool
  jobs : List V
  assist : List V

structure Agenda.Good (a : Agenda V) (m : V → V) (P R : Finset V) : Prop where
  nodup : ∀ i, (a.family i).Nodup
  family : ∀ i j, i ∈ a.family j ↔ m i = j
  mask : ∀ i, a.mask i = true ↔ i ∈ P
  jobs : a.jobs.toFinset = P
  assist : a.assist.toFinset = R

namespace Agenda

def gather (m : V → V) (g : V → List V) : List V → Result (V → List V)
  | [] => ⟨g,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    let r := gather m g l
    ⟨Function.update r.value (m i) (i::r.value (m i)),r.cost+steps [
      .read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.write,
      .read,.read,.read,.write,.write]⟩

omit [Fintype V] in
theorem gather_ok (m : V → V) (l : List V) :
    (gather m (fun _ => []) l).value = (fun j => l.filter fun i => decide (m i = j)) ∧
    (gather m (fun _ => []) l).cost = 4+19*l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [gather,ih.1,ih.2,steps,List.length_cons,List.length_nil]
    refine ⟨?_,by omega⟩
    funext j
    by_cases z : j = m i
    · subst j; simp
    simp [Ne.symm z,z]

def empty (v : Index V) (m : V → V) : Result (Agenda V) :=
  let r := Desk.blank v []
  let x := gather m r.value v.list
  let a := Desk.blank v false
  ⟨⟨v,x.value,a.value,[],[]⟩,r.cost+x.cost+a.cost+steps [
    .read,.read,.jump,.read,.write,.read,.read,.read,.read,.jump,.read,.write,
    .read,.read,.jump,.read,.write,.read,.write,.read,.write,.read,.write,.write,.write]⟩

omit [Fintype V] in
theorem empty_ok (v : Index V) (m : V → V) :
    (empty v m).value.Good m ∅ ∅ ∧ (empty v m).cost ≤ 50*(v.len+1) := by
  obtain ⟨e,f⟩ := gather_ok m v.list
  obtain ⟨b,c⟩ := Desk.blank_ok v ([] : List V)
  obtain ⟨x,z⟩ := Desk.blank_ok v false
  simp only [empty,b,e,f,x,steps,List.length_nil,List.length_cons]
  refine ⟨⟨fun _ => v.nodup.filter _,by simp [v.contains],by simp,by simp,by simp⟩,?_⟩
  unfold Index.len at *
  omega

end Agenda

def push (l w : List V) : Result (List V) :=
  match l with
  | [] => ⟨w,steps [.read,.jump,.read,.write]⟩
  | i::t =>
    let r := push t w
    ⟨i::r.value,r.cost+steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem push_ok (l w : List V) : (push l w).value = l ++ w ∧
    (push l w).cost = 4+10*l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [push,ih.1,ih.2,steps,List.length_cons,List.length_nil]
    exact ⟨rfl,by omega⟩

end
end FastLDMI.Gliding
