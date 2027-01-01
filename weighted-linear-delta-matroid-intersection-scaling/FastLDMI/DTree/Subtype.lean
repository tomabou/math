import FastLDMI.DTree.Project

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Forming an indexed subset by a scalar scan -/

open Arms.Dag Blocking MM
namespace Index
variable {A : Type} {n m k : ℕ} {l : List V} {p : V → MM.Result A}

open Blocking.Emit
omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]


def filter (v : Index V) (p : V → Prop) (f : V → Result Bool)
    (h : ∀ i, (f i).value = true ↔ p i) : Result (Index (Subtype p)) :=
  let w := Seq.select f v.list
  have e : w.value = v.list.filter (fun i => (f i).value) := by
    unfold w
    generalize v.list = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [Seq.select,List.filter_cons,ih]
      split <;> rfl
  have o : ∀ i, i ∈ w.value ↔ p i := by
    intro i
    rw [e,List.mem_filter,h,and_iff_right (v.contains i)]
  have k := fun i => (o i).mp
  ⟨⟨w.value.attachWith p k,by
      apply List.Nodup.of_map Subtype.val
      have a : List.map Subtype.val (w.value.attachWith p k) = w.value :=
        (List.attachWith_map_val (f:=id) k).trans (List.map_id _)
      rw [a,e]
      exact v.nodup.filter _,
      fun i => (List.mem_attachWith _ _).mpr ((o _).mpr i.property)⟩,
    w.cost+steps [.read,.read,.jump,.write]⟩

theorem filter_cost (v : Index V) (p : V → Prop) (f : V → Result Bool)
    (h : ∀ i, (f i).value = true ↔ p i) (t : ∀ i, (f i).cost ≤ n) :
    (filter v p f h).cost ≤ 7+(10+n)*v.len := by
  have r := (Seq.select_le f v.list _ (fun _ => rfl) t).2
  simp only [filter,steps,List.length_cons,List.length_nil,len]
  omega

def some (v : Index V) : Result (Index (Option V)) :=
  let x := Seq.maps (fun i => ⟨Option.some i,steps [.read,.write]⟩) v.list
  have e : x.value = v.list.map Option.some :=
    (Seq.maps_le (T:=2) _ _ _ (fun _ => rfl) (fun _ => le_rfl)).1
  ⟨⟨none :: x.value,by
      rw [e,List.nodup_cons]
      exact ⟨by simp,v.nodup.map (fun _ _ e => Option.some.inj e)⟩,
      fun i => by cases i <;> simp [e,v.contains]⟩,x.cost+steps [.read,.read,.jump,.read,.write]⟩

theorem some_cost (v : Index V) : (some v).cost ≤ 8+11*v.len := by
  have p := (Seq.maps_le (T:=2) (fun i => ⟨Option.some i,2⟩) v.list _
    (fun _ => rfl) (fun _ => le_rfl)).2
  change (Seq.maps (fun i => ⟨Option.some i,2⟩) v.list).cost+5 ≤ _
  unfold len; omega

end Index

end
end FastLDMI.DTree
