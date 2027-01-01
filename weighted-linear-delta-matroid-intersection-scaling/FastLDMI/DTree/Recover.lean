import FastLDMI.DTree.Scan

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Decoding the selected raw vertices into per-child choices -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}


def firstIn (a : Heads g) (j : I) : List V → Result (Part g j)
  | [] => ⟨a j,steps [.read,.jump,.read,.read,.write]⟩
  | i::l =>
    if e : g i = j then ⟨⟨i,e⟩,steps [.read,.jump,.read,.read,.read,.jump,.read,.write]⟩
    else
      let t := firstIn a j l
      ⟨t.value,t.cost+steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.read,
        .jump,.write]⟩

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem firstIn_ok (a : Heads g) (j : I) (l : List V) :
    ((firstIn a j l).value.val ∈ l ∨
      (firstIn a j l).value = a j ∧ ∀ i ∈ l, g i ≠ j) ∧
    (firstIn a j l).cost ≤ 5+11*l.length := by
  induction l with
  | nil => simp [firstIn,steps]
  | cons i l h =>
    rw [firstIn,List.length_cons]
    split
    · exact ⟨Or.inl (List.mem_cons_self ..),by simp [steps];omega⟩
    next m =>
      simp only [steps,List.length_cons,List.length_nil]
      refine ⟨?_,by omega⟩
      rcases h.1 with p|⟨p,q⟩
      · exact Or.inl (List.mem_cons_of_mem _ p)
      exact Or.inr ⟨p,by simpa [m] using q⟩

def recover (u : Index I) (a : Heads g) (l : List V) :=
  u.typed a (fun i => firstIn a i l)

omit [DecidableEq V] [Fintype V] in
theorem recover_cost (u : Index I) (a : Heads g) (l : List V) :
    (recover u a l).cost ≤ 9+(18+11*l.length)*u.len := by
  unfold recover
  rw [(u.typed_ok _ _ _ (fun _ => rfl)).2]
  have s := sum_le_sum (s:=(univ : Finset I)) (fun i _ => (firstIn_ok a i l).2)
  rw [sum_const,card_univ,smul_eq_mul,← u.length] at s
  nlinarith only [s]

omit [Fintype I] in
theorem firstIn_val {z : Heads g} {l : List V} (j : I)
    (s : Port.Distinct (Port.hub a) l.toFinset)
    (e : exposed a z = Port.spread (Port.hub a) l.toFinset) :
    (firstIn a j l).value = z j := by
  obtain ⟨_,m⟩ := Port.distinct_iff.mp s
  rcases (firstIn_ok a j l).1 with k|⟨p,q⟩
  · let y := (firstIn a j l).value
    have n : y.val ∈ l.toFinset := List.mem_toFinset.mpr k
    have w : y ≠ a j := fun h => m _ n (by rw [Port.hub_at a y,← h]; exact n)
    have v : y.val ∈ exposed a z := e.symm ▸ Port.spread_mem.mpr (Or.inr n)
    rw [← mem_cut g (x:=y),cut_exposed,pattern,mem_symmDiff] at v
    simpa [w] using v
  rw [p]
  by_contra t
  have v : (z j).val ∈ exposed a z := by
    rw [← mem_cut g (x:=z j),cut_exposed,pattern,mem_symmDiff];simp [Ne.symm t]
  rw [e,Port.spread_mem] at v
  rcases v with ⟨i,k,r⟩|k
  · exact q i (List.mem_toFinset.mp k) (by rw [← Port.group a i,r,(z j).property])
  exact q _ (List.mem_toFinset.mp k) (z j).property

theorem recovered {l : List V} (u : Index I)
    (m : Complete (copies (Port.hub a) E F B) l.toFinset) :
    (active a (recover u a l).value).card = l.toFinset.card ∧
    IsUnit (table a (atoms K (recover u a l).value) E F B).det := by
  obtain ⟨z,h,r,p⟩ := found_header m
  unfold Complete copies at m
  rw [Port.packed] at m
  unfold recover
  rw [(u.typed_ok a (fun i => firstIn a i l) z (fun i => firstIn_val i m.1 p)).1]
  exact ⟨h.symm,r⟩

end
end FastLDMI.DTree
