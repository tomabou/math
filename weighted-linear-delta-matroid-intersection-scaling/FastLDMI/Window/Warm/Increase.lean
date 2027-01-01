import FastLDMI.Window.Warm.Keep

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}

/-! # Extending permissions and the set of dormant contacts -/

def raiseSet (R : Finset V) (l : List V) (o : Bool) :=
  if o then R ∪ l.toFinset else R

def weight (l : List V) (o : Bool) := if o then l.length else 0

namespace Agenda

def permit (_ : V) (_ : Bool) : Result Bool := ⟨true,steps [.write]⟩

def admit (Q : Agenda V) (l : List V) (o : Bool) :=
  let a := push l Q.jobs
  let b := if o then push l Q.assist else ⟨Q.assist,steps [.read,.write]⟩
  let e := Desk.patch permit l Q.mask
  (⟨{Q with jobs := a.value,assist := b.value,mask := e.value},
    a.cost+b.cost+e.cost+steps [.read,.read,.read,.jump,.read,.write,
      .read,.jump,.read,.read,.read,.jump,.read,.write,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Agenda V))

omit [Fintype V] in
theorem Good.admit {m : V → V} (a : Q.Good m P R) (l : List V) (o : Bool) :
    (Q.admit l o).value.Good m (P ∪ l.toFinset) (raiseSet R l o) ∧
    (Q.admit l o).value.jobs.length = Q.jobs.length+l.length ∧
    (Q.admit l o).value.assist.length = Q.assist.length+weight l o ∧
    (Q.admit l o).cost ≤ 60*(l.length+1) := by
  have e : ∀ i, (Desk.patch permit l Q.mask).value i = true ↔ i ∈ P ∪ l.toFinset := by
    intro i
    rw [Desk.patch_value (f := permit) (fun _ _ => rfl)]
    by_cases x : i ∈ l
    · simp [x,permit]
    simp [x,a.mask]
  have t := Desk.patch_cost (f := permit) (κ := 1) (fun _ _ => le_rfl) l Q.mask
  cases o <;>
    simp only [Agenda.admit,raiseSet,weight,Bool.false_eq_true,if_false,if_true,
      (push_ok ..).1,(push_ok ..).2,steps,List.length_nil,List.length_cons,List.length_append]
  · refine ⟨⟨a.nodup,a.family,e,?_,a.assist⟩,by omega,by omega,by omega⟩
    rw [List.toFinset_append,a.jobs,Finset.union_comm]
  refine ⟨⟨a.nodup,a.family,e,?_,?_⟩,by omega,by omega,by omega⟩
  · rw [List.toFinset_append,a.jobs,Finset.union_comm]
  rw [List.toFinset_append,a.assist,Finset.union_comm]

end Agenda

end
end FastLDMI.Gliding
