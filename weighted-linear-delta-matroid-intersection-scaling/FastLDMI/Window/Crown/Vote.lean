import FastLDMI.Window.Crown.Count

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

def argmax (m : V → V) (b : V → ℕ) (h : V) : List V → Result V
  | [] => ⟨h,steps [.read,.jump,.write]⟩
  | i::l =>
    let z := argmax m b h l
    ⟨if b (m z.value) ≤ b (m i) then i else z.value,z.cost+
      steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.jump,.write]⟩

theorem argmax_ok (m : V → V) (b : V → ℕ) (l : List V) (p : h ∈ C)
    (t : ∀ i ∈ l, i ∈ C) :
    let y := argmax m b h l
    y.value ∈ C ∧ (∀ i ∈ l, b (m i) ≤ b (m y.value)) ∧ y.cost ≤ 3+17*l.length := by
  induction l with
  | nil => exact ⟨p,by simp,Nat.le_add_right _ _⟩
  | cons i l ih =>
    obtain ⟨x,u,q⟩ := ih (fun j m => t j (List.mem_cons_of_mem _ m))
    simp only [argmax,steps,List.length_cons,List.length_nil]
    refine ⟨by split; exact t i List.mem_cons_self; exact x,?_,by omega⟩
    intro j a
    rcases List.mem_cons.mp a with rfl|e
    · split <;> omega
    have := u j e; split <;> omega

def poll (v : Axis V) (m : V → V) (C : Finset V) (h : V) :=
  let l := kept v C
  let x := count v m l.value
  let y := argmax m x.value h l.value
  (⟨y.value,l.cost+x.cost+y.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.write]⟩ : Result V)

theorem poll_ok (v : Axis V) (m : V → V) (p : h ∈ C) :
    let y := poll v m C h
    y.value ∈ C ∧ Major C m (part C m y.value) ∧ y.cost ≤ 60*(v.len+1) := by
  obtain ⟨a,_,q,t⟩ := kept_ok v C
  obtain ⟨u,w,e⟩ := argmax_ok m (count v m (kept v C).value).value _ p (fun i => (a i).mp)
  refine ⟨u,⟨⟨_,u,rfl⟩,?_⟩,?_⟩
  · intro i j;rw [← count_ok v,← count_ok v]; exact w _ ((a i).mpr j)
  have x := count_time v m (kept v C).value
  have := Session.Add.width v C
  simp only [poll,steps,List.length_nil,List.length_cons]
  omega

end Crown

end
end FastLDMI.Gliding
